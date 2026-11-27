import LeanCalc
import Std.Data.TreeMap.Lemmas
import Init.Data.String.Lemmas

/- Kernel-checked properties of production LeanCalc definitions.
   These do not certify native code, the OS, or all spreadsheet features. -/
set_option linter.unusedSimpArgs false
namespace LeanCalcProofs

-- Storage and bounds.
theorem blank_read (size i : Nat) : (Sheet.blank size).get i = "" := by
  simp [Sheet.blank, Sheet.get]

theorem write_size (s : Sheet) (i : Nat) (v : String) :
    (s.setIfInBounds i v).size = s.size := by
  unfold Sheet.setIfInBounds
  split <;> simp only

theorem write_outside (s : Sheet) (i : Nat) (v : String) (h : s.size ≤ i) :
    s.setIfInBounds i v = s := by
  simp [Sheet.setIfInBounds, h]

theorem read_write (s : Sheet) (i : Nat) (v : String) (h : i < s.size) :
    (s.setIfInBounds i v).get i = v := by
  simp [Sheet.setIfInBounds, Nat.not_le.mpr h, Sheet.get]
  split <;> simp_all

theorem read_other (s : Sheet) (i j : Nat) (v : String) (h : j ≠ i) :
    (s.setIfInBounds i v).get j = s.get j := by
  unfold Sheet.setIfInBounds
  split
  · rfl
  · split <;> simp [Sheet.get, Std.TreeMap.getElem?_erase,
      Std.TreeMap.getElem?_insert, h, Ne.symm h]

theorem extract_size (s : Sheet) (first last : Nat) :
    (s.extract first last).size = min last s.size - first := rfl

theorem extract_bounded (s : Sheet) (first last : Nat) :
    (s.extract first last).size ≤ s.size ∧
    (s.extract first last).size ≤ last-first := by
  simp only [extract_size]
  omega

theorem extract_reversed (s : Sheet) (first last : Nat) (h : last ≤ first) :
    (s.extract first last).size = 0 := by
  simp only [extract_size]
  omega

theorem dense_size (s : Sheet) : s.toArray.size = s.size := by
  simp [Sheet.toArray, Sheet.toList]

theorem valid_cell_contract (s : String) :
    Phase2.validCell s = true ↔ s.length ≤ 4096 ∧ s.contains '\u0000' = false := by
  simp [Phase2.validCell]

theorem navigation_bounded (i size : Nat) (direction : String)
    (hi : i < size) (hrows : size % 26 = 0) : moveCell i direction size < size := by
  unfold moveCell
  split <;> first | (split <;> omega) | omega

-- Evaluation limits and terminal values.
theorem tick_zero : tick.run 0 = .error "#LIMIT!" := rfl

theorem tick_succ (budget : Nat) : tick.run (budget+1) = .ok ((), budget) := by
  rfl

theorem eval_depth_zero (b : Phase2.Book) (seen : List (Nat × Nat)) (si i budget : Nat) :
    (Phase2.eval 0 b seen si i).run budget = .error "#LIMIT!" := rfl

theorem expr_depth_zero (b : Phase2.Book) (seen : List (Nat × Nat)) (si budget : Nat)
    (e : Phase2.Expr) :
    (Phase2.evalExpr 0 b seen si e).run budget = .error "#LIMIT!" := rfl

theorem expr_budget_zero (fuel : Nat) (b : Phase2.Book) (seen : List (Nat × Nat))
    (si : Nat) (e : Phase2.Expr) :
    (Phase2.evalExpr fuel b seen si e).run 0 = .error "#LIMIT!" := by
  cases fuel <;> rfl

theorem eval_number (fuel budget : Nat) (b : Phase2.Book) (seen : List (Nat × Nat))
    (si : Nat) (q : Rat) :
    (Phase2.evalExpr (fuel+1) b seen si (.num q)).run (budget+1) =
      .ok (.number q, budget) := by
  rfl

theorem eval_error (fuel budget : Nat) (b : Phase2.Book) (seen : List (Nat × Nat))
    (si : Nat) (error : String) :
    (Phase2.evalExpr (fuel+1) b seen si (.err error)).run (budget+1) =
      .error error := by
  rfl


@[simp] private theorem run_bind {α β : Type} (x : Eval α) (f : α → Eval β) (n : Nat) :
    (x >>= f).run n = (x.run n >>= fun (v,k) => (f v).run k) := rfl
@[simp] private theorem run_pure {α : Type} (x : α) (n : Nat) :
    (pure x : Eval α).run n = .ok (x,n) := rfl
@[simp] private theorem run_lift {α : Type} (x : Except String α) (n : Nat) :
    (liftM x : Eval α).run n = (x >>= fun v => Except.ok (v,n)) := rfl
@[simp] private theorem run_throw {α : Type} (e : String) (n : Nat) :
    (throw e : Eval α).run n = .error e := rfl

@[simp] private theorem except_ok_bind {α β : Type} (x : α) (f : α → Except String β) :
    ((Except.ok x : Except String α) >>= f) = f x := rfl
@[simp] private theorem except_error_bind {α β : Type} (e : String) (f : α → Except String β) :
    ((Except.error e : Except String α) >>= f) = .error e := rfl
@[simp] private theorem except_ok_map {α β : Type} (x : α) (f : α → β) :
    f <$> (Except.ok x : Except String α) = .ok (f x) := rfl

@[simp] private theorem except_pure {α : Type} (x : α) :
    (pure x : Except String α) = .ok x := rfl
@[simp] private theorem except_throw {α : Type} (e : String) :
    (throw e : Except String α) = .error e := rfl
@[simp] private theorem except_error_map {α β : Type} (e : String) (f : α → β) :
    f <$> (Except.error e : Except String α) = .error e := rfl

-- Compositional evaluator lemmas: child results determine the parent result.
private theorem eval_neg_of (fuel n k : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (si : Nat) (a : Phase2.Expr) (x : Rat)
    (ha : (Phase2.evalExpr fuel b seen si a).run n = .ok (.number x,k)) :
    (Phase2.evalExpr (fuel+1) b seen si (.neg a)).run (n+1) = .ok (.number (-x),k) := by
  rw [Phase2.evalExpr]
  simp [tick_succ, ha, Phase2.number, Except.bind, Except.map]

private theorem eval_add_of (fuel n k l : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (si : Nat) (a c : Phase2.Expr) (x y : Rat)
    (ha : (Phase2.evalExpr fuel b seen si a).run n = .ok (.number x,k))
    (hc : (Phase2.evalExpr fuel b seen si c).run k = .ok (.number y,l)) :
    (Phase2.evalExpr (fuel+1) b seen si (.bin "+" a c)).run (n+1) = .ok (.number (x+y),l) := by
  rw [Phase2.evalExpr]
  simp [tick_succ, ha, hc, Phase2.number, Except.bind, Except.map]

private theorem eval_sub_of (fuel n k l : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (si : Nat) (a c : Phase2.Expr) (x y : Rat)
    (ha : (Phase2.evalExpr fuel b seen si a).run n = .ok (.number x,k))
    (hc : (Phase2.evalExpr fuel b seen si c).run k = .ok (.number y,l)) :
    (Phase2.evalExpr (fuel+1) b seen si (.bin "-" a c)).run (n+1) = .ok (.number (x-y),l) := by
  rw [Phase2.evalExpr]
  simp [tick_succ, ha, hc, Phase2.number, Except.bind, Except.map]

private theorem eval_mul_of (fuel n k l : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (si : Nat) (a c : Phase2.Expr) (x y : Rat)
    (ha : (Phase2.evalExpr fuel b seen si a).run n = .ok (.number x,k))
    (hc : (Phase2.evalExpr fuel b seen si c).run k = .ok (.number y,l)) :
    (Phase2.evalExpr (fuel+1) b seen si (.bin "*" a c)).run (n+1) = .ok (.number (x*y),l) := by
  rw [Phase2.evalExpr]
  simp [tick_succ, ha, hc, Phase2.number, Except.bind, Except.map]

private theorem eval_div_of (fuel n k l : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (si : Nat) (a c : Phase2.Expr) (x y : Rat)
    (hy : y ≠ 0)
    (ha : (Phase2.evalExpr fuel b seen si a).run n = .ok (.number x,k))
    (hc : (Phase2.evalExpr fuel b seen si c).run k = .ok (.number y,l)) :
    (Phase2.evalExpr (fuel+1) b seen si (.bin "/" a c)).run (n+1) = .ok (.number (x/y),l) := by
  rw [Phase2.evalExpr]
  simp [tick_succ, ha, hc, hy, Phase2.number, Except.bind, Except.map]

/-- Independent exact-rational semantics for a fragment of the real AST.
The last indices are required depth and exact successful evaluation work. -/
inductive Exact : Phase2.Expr → Rat → Nat → Nat → Prop where
  | num (q : Rat) : Exact (.num q) q 1 1
  | neg {a x d c} : Exact a x d c → Exact (.neg a) (-x) (d+1) (c+1)
  | add {a b x y da db ca cb} : Exact a x da ca → Exact b y db cb →
      Exact (.bin "+" a b) (x+y) (max da db+1) (ca+cb+1)
  | sub {a b x y da db ca cb} : Exact a x da ca → Exact b y db cb →
      Exact (.bin "-" a b) (x-y) (max da db+1) (ca+cb+1)
  | mul {a b x y da db ca cb} : Exact a x da ca → Exact b y db cb →
      Exact (.bin "*" a b) (x*y) (max da db+1) (ca+cb+1)
  | div {a b x y da db ca cb} : Exact a x da ca → Exact b y db cb →
      y ≠ 0 → Exact (.bin "/" a b) (x/y) (max da db+1) (ca+cb+1)

/-- Universal correctness and exact work accounting for arbitrarily nested expressions. -/
theorem exact_evaluation {e q depth cost} (h : Exact e q depth cost)
    (b : Phase2.Book) (seen : List (Nat × Nat)) (si fuel budget : Nat)
    (hf : depth ≤ fuel) (hb : cost ≤ budget) :
    (Phase2.evalExpr fuel b seen si e).run budget = .ok (.number q,budget-cost) := by
  induction h generalizing fuel budget with
  | num q =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          cases budget with
          | zero => omega
          | succ budget => exact eval_number fuel budget b seen si q
  | @neg a x d c h ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          cases budget with
          | zero => omega
          | succ n =>
              have ha := ih fuel n (by omega) (by omega)
              have result := eval_neg_of fuel n (n-c) b seen si a x ha
              simpa using result
  | @add a z x y da db ca cb ha hz iha ihz =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          cases budget with
          | zero => omega
          | succ n =>
              have ea := iha fuel n (by omega) (by omega)
              have ez := ihz fuel (n-ca) (by omega) (by omega)
              have result := eval_add_of fuel n (n-ca) (n-ca-cb) b seen si a z x y ea ez
              have arithmetic : n-ca-cb = n+1-(ca+cb+1) := by omega
              simpa only [arithmetic, Nat.succ_eq_add_one] using result
  | @sub a z x y da db ca cb ha hz iha ihz =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          cases budget with
          | zero => omega
          | succ n =>
              have ea := iha fuel n (by omega) (by omega)
              have ez := ihz fuel (n-ca) (by omega) (by omega)
              have result := eval_sub_of fuel n (n-ca) (n-ca-cb) b seen si a z x y ea ez
              have arithmetic : n-ca-cb = n+1-(ca+cb+1) := by omega
              simpa only [arithmetic, Nat.succ_eq_add_one] using result
  | @mul a z x y da db ca cb ha hz iha ihz =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          cases budget with
          | zero => omega
          | succ n =>
              have ea := iha fuel n (by omega) (by omega)
              have ez := ihz fuel (n-ca) (by omega) (by omega)
              have result := eval_mul_of fuel n (n-ca) (n-ca-cb) b seen si a z x y ea ez
              have arithmetic : n-ca-cb = n+1-(ca+cb+1) := by omega
              simpa only [arithmetic, Nat.succ_eq_add_one] using result
  | @div a z x y da db ca cb ha hz hy iha ihz =>
      cases fuel with
      | zero => omega
      | succ fuel =>
          cases budget with
          | zero => omega
          | succ n =>
              have ea := iha fuel n (by omega) (by omega)
              have ez := ihz fuel (n-ca) (by omega) (by omega)
              have result := eval_div_of fuel n (n-ca) (n-ca-cb) b seen si a z x y hy ea ez
              have arithmetic : n-ca-cb = n+1-(ca+cb+1) := by omega
              simpa only [arithmetic, Nat.succ_eq_add_one] using result


-- Privacy: an exact closed formula cannot observe any workbook or context data.
theorem exact_workbook_noninterference {e q depth cost} (h : Exact e q depth cost)
    (b₁ b₂ : Phase2.Book) (seen₁ seen₂ : List (Nat × Nat))
    (si₁ si₂ fuel budget : Nat) (hf : depth ≤ fuel) (hb : cost ≤ budget) :
    (Phase2.evalExpr fuel b₁ seen₁ si₁ e).run budget =
    (Phase2.evalExpr fuel b₂ seen₂ si₂ e).run budget := by
  rw [exact_evaluation h b₁ seen₁ si₁ fuel budget hf hb,
      exact_evaluation h b₂ seen₂ si₂ fuel budget hf hb]

/-- The actual IO adapter is pure on a successful exact evaluation.
This is not a theorem about rendering, clipboard, or the whole event handler. -/
theorem exact_io_no_effects {e q depth cost} (h : Exact e q depth cost)
    (b : Phase2.Book) (seen : List (Nat × Nat)) (si fuel budget : Nat)
    (hf : depth ≤ fuel) (hb : cost ≤ budget) :
    unwrap ((Phase2.evalExpr fuel b seen si e).run' budget) =
      (pure (.number q) : IO Phase2.Value) := by
  have he := exact_evaluation h b seen si fuel budget hf hb
  change Phase2.evalExpr fuel b seen si e budget = _ at he
  unfold StateT.run'
  rw [he]
  rfl

-- IF is lazy: the other branch may be any expression, including an error.
theorem if_zero_lazy (fuel n k : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (si : Nat) (condition yes no : Phase2.Expr)
    (h : (Phase2.evalExpr fuel b seen si condition).run n = .ok (.number 0,k)) :
    (Phase2.evalExpr (fuel+1) b seen si (.call "IF" [condition,yes,no])).run (n+1) =
      (Phase2.evalExpr fuel b seen si no).run k := by
  rw [Phase2.evalExpr]
  simp [tick_succ, h, Phase2.number]

theorem if_nonzero_lazy (fuel n k : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (si : Nat) (condition yes no : Phase2.Expr) (q : Rat)
    (hq : q ≠ 0)
    (h : (Phase2.evalExpr fuel b seen si condition).run n = .ok (.number q,k)) :
    (Phase2.evalExpr (fuel+1) b seen si (.call "IF" [condition,yes,no])).run (n+1) =
      (Phase2.evalExpr fuel b seen si yes).run k := by
  rw [Phase2.evalExpr]
  simp [tick_succ, h, hq, Phase2.number]

theorem division_by_zero (fuel n k l : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (si : Nat) (a c : Phase2.Expr) (x : Rat)
    (ha : (Phase2.evalExpr fuel b seen si a).run n = .ok (.number x,k))
    (hc : (Phase2.evalExpr fuel b seen si c).run k = .ok (.number 0,l)) :
    (Phase2.evalExpr (fuel+1) b seen si (.bin "/" a c)).run (n+1) = .error "#DIV/0!" := by
  rw [Phase2.evalExpr]
  simp [tick_succ, ha, hc, Phase2.number]

-- Reference resolution proves both indices lie inside actual storage.
theorem resolved_indices_bounded (b : Phase2.Book) (context si i : Nat) (r : Phase2.Ref)
    (h : Phase2.resolve b context r = .ok (si,i)) :
    si < b.size ∧ i < b[si]!.cells.size := by
  cases hs : r.sheet with
  | none =>
      simp [Phase2.resolve, hs] at h
      split at h <;> simp_all
      omega
  | some name =>
      cases hl : Phase2.sheetIndex b name with
      | none => simp [Phase2.resolve, hs, hl] at h
      | some sh =>
          simp [Phase2.resolve, hs, hl] at h
          split at h <;> simp_all
          omega

-- Undo/redo preserve the recorded workbook snapshot, including the active sheet.
theorem undo_empty (m : Phase2.Model) (h : m.undo = []) : Phase2.undoModel m = m := by
  simp [Phase2.undoModel, h]

theorem redo_empty (m : Phase2.Model) (h : m.redo = []) : Phase2.redoModel m = m := by
  simp [Phase2.redoModel, h]

theorem undo_then_redo_snapshot (m : Phase2.Model) (s : Phase2.Snapshot)
    (rest : List Phase2.Snapshot) (h : m.undo = s::rest) :
    (Phase2.redoModel (Phase2.undoModel m)).toSnapshot = m.toSnapshot := by
  simp [Phase2.undoModel, Phase2.redoModel, h]

theorem redo_then_undo_snapshot (m : Phase2.Model) (s : Phase2.Snapshot)
    (rest : List Phase2.Snapshot) (h : m.redo = s::rest) :
    (Phase2.undoModel (Phase2.redoModel m)).toSnapshot = m.toSnapshot := by
  simp [Phase2.undoModel, Phase2.redoModel, h]

theorem changed_edit_clears_redo (m : Phase2.Model) (b : Phase2.Book) (active : Nat)
    (h : (b == m.book) = false) : (Phase2.updateBook m b active).redo = [] := by
  simp [Phase2.updateBook, h]

theorem changed_edit_history_bound (m : Phase2.Model) (b : Phase2.Book) (active : Nat)
    (h : (b == m.book) = false) : (Phase2.updateBook m b active).undo.length ≤ 100 := by
  simp [Phase2.updateBook, h]
  omega


-- Independent recursive specifications for exact aggregate arithmetic.
def sumSpec : List Rat → Rat
  | [] => 0
  | q::qs => q + sumSpec qs

def productSpec : List Rat → Rat
  | [] => 1
  | q::qs => q * productSpec qs

private theorem sum_fold (xs : List Rat) (start : Rat) :
    xs.foldl (·+·) start = start + sumSpec xs := by
  induction xs generalizing start with
  | nil => simp [sumSpec, Rat.add_zero]
  | cons x xs ih => simp [List.foldl, sumSpec, ih, Rat.add_assoc]

private theorem product_fold (xs : List Rat) (start : Rat) :
    xs.foldl (·*·) start = start * productSpec xs := by
  induction xs generalizing start with
  | nil => simp [productSpec]
  | cons x xs ih => simp [List.foldl, productSpec, ih, Rat.mul_assoc]

private theorem squares_fold (xs : List Rat) (start : Rat) :
    xs.foldl (fun a q => a+q*q) start = start + sumSpec (xs.map fun q => q*q) := by
  induction xs generalizing start with
  | nil => simp [sumSpec, Rat.add_zero]
  | cons x xs ih => simp [List.foldl, sumSpec, ih, Rat.add_assoc]

theorem absolute_value (q : Rat) : MathFunctions.apply "ABS" [q] =
    .ok (if q < 0 then -q else q) := by
  simp [MathFunctions.apply, MathFunctions.absQ]

theorem sign_value (q : Rat) : MathFunctions.apply "SIGN" [q] =
    .ok (if q < 0 then -1 else if q = 0 then 0 else 1) := by
  simp [MathFunctions.apply]

theorem not_value (q : Rat) : MathFunctions.apply "NOT" [q] =
    .ok (if q = 0 then 1 else 0) := by
  simp [MathFunctions.apply]

theorem int_floor (q : Rat) : MathFunctions.apply "INT" [q] = .ok (Rat.ofInt q.floor) := by
  simp [MathFunctions.apply]

theorem mod_value (x y : Rat) (hy : y ≠ 0) : MathFunctions.apply "MOD" [x,y] =
    .ok (x-y*Rat.ofInt (x/y).floor) := by
  simp [MathFunctions.apply, hy]

theorem mod_zero_error (x : Rat) : MathFunctions.apply "MOD" [x,0] = .error "#DIV/0!" := by
  simp [MathFunctions.apply]

theorem quotient_value (x y : Rat) (hy : y ≠ 0) : MathFunctions.apply "QUOTIENT" [x,y] =
    .ok (Rat.ofInt (MathFunctions.truncQ (x/y))) := by
  simp [MathFunctions.apply, hy]

theorem quotient_zero_error (x : Rat) : MathFunctions.apply "QUOTIENT" [x,0] = .error "#DIV/0!" := by
  simp [MathFunctions.apply]

theorem saverage_correct (xs : List Rat) : MathFunctions.apply "SAVERAGE" xs =
    if xs = [] then .error "#DIV/0!"
    else .ok (sumSpec xs / Rat.ofInt (Int.ofNat xs.length)) := by
  simp [MathFunctions.apply, sum_fold, Rat.zero_add]

theorem product_correct (xs : List Rat) : MathFunctions.apply "PRODUCT" xs =
    .ok (if xs = [] then 0 else productSpec xs) := by
  simp [MathFunctions.apply, product_fold]

theorem sumsq_correct (xs : List Rat) : MathFunctions.apply "SUMSQ" xs =
    .ok (sumSpec (xs.map fun q => q*q)) := by
  simp [MathFunctions.apply, squares_fold, Rat.zero_add]

-- Actual post-prompt action, definitionally connected to the production handler.
def discardDecision (answer : String) : IO Bool :=
  if answer == "yes" then saveFile false else pure (answer == "no")

theorem discard_prompt_decomposition : mayDiscard = (do
    commit
    if (← model.get).book == (← saved.get) then return true
    let answer ← tk #["tk_messageBox","-type","yesnocancel","-icon","question","-message","Save changes to this workbook?"]
    discardDecision answer) := rfl

theorem cancel_prompt_no_effects (answer : String) (hy : answer ≠ "yes") (hn : answer ≠ "no") :
    discardDecision answer = pure false := by
  simp [discardDecision, hy]
  rw [show (answer == "no") = false from beq_eq_false_iff_ne.mpr hn]

theorem discard_prompt_no_save : discardDecision "no" = pure true := rfl


theorem abs_matches_rational_abs (q : Rat) : MathFunctions.absQ q = q.abs := by
  unfold MathFunctions.absQ
  split
  · exact (Rat.abs_of_nonpos (Rat.le_of_lt ‹q < 0›)).symm
  · exact (Rat.abs_of_nonneg (Rat.not_lt.mp ‹¬q < 0›)).symm

theorem abs_nonnegative (q : Rat) : 0 ≤ MathFunctions.absQ q := by
  rw [abs_matches_rational_abs]
  exact Rat.abs_nonneg

theorem abs_negation_invariant (q : Rat) : MathFunctions.absQ (-q) = MathFunctions.absQ q := by
  simp [abs_matches_rational_abs]

theorem abs_wrong_arity (xs : List Rat) (h : xs.length ≠ 1) :
    MathFunctions.apply "ABS" xs = .error "#VALUE!" := by
  simp [MathFunctions.apply, h]

theorem mod_wrong_arity (xs : List Rat) (h : xs.length ≠ 2) :
    MathFunctions.apply "MOD" xs = .error "#VALUE!" := by
  simp [MathFunctions.apply, h]

theorem round_digit_limit (x digits : Rat) (h : (MathFunctions.truncQ digits).natAbs > 100) :
    MathFunctions.apply "ROUND" [x,digits] = .error "#NUM!" := by
  simp [MathFunctions.apply, h]

theorem factorial_domain (x : Rat) (h : x < 0 ∨ 170 < x) :
    MathFunctions.apply "FACT" [x] = .error "#NUM!" := by
  simp [MathFunctions.apply, h]

theorem logarithm_domain (x base : Rat) (h : x ≤ 0 ∨ base ≤ 0 ∨ base = 1) :
    MathFunctions.apply "LOG" [x,base] = .error "#NUM!" := by
  rcases h with h | h | h <;> simp [MathFunctions.apply, h]

theorem power_zero_negative (y : Rat) (h : y < 0) :
    MathFunctions.power 0 y = .error "#DIV/0!" := by
  simp [MathFunctions.power, h]

-- A visible error is returned before attempting to read an invalid cell.
theorem eval_invalid_sheet (fuel budget si i : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (h : b.size ≤ si) :
    (Phase2.eval (fuel+1) b seen si i).run (budget+1) = .error "#REF!" := by
  rw [Phase2.eval]
  simp [tick_succ, h]

theorem eval_invalid_cell (fuel budget si i : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (h : b[si]!.cells.size ≤ i) :
    (Phase2.eval (fuel+1) b seen si i).run (budget+1) = .error "#REF!" := by
  rw [Phase2.eval]
  simp [tick_succ, h]

theorem eval_cycle (fuel budget si i : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (hs : si < b.size) (hi : i < b[si]!.cells.size)
    (h : (si,i) ∈ seen) :
    (Phase2.eval (fuel+1) b seen si i).run (budget+1) = .error "#CYCLE!" := by
  rw [Phase2.eval]
  simp [tick_succ, Nat.not_le.mpr hs, Nat.not_le.mpr hi, h]


-- These equalities refer directly to the current production save functions.
theorem save_file_decomposition (saveAs : Bool) : saveFile saveAs = (do
  commit
  let old ← filePath.get
  let path ← if saveAs || old == "" || !FileFormats.writable old then chooseSavePath old else pure old
  saveToPath old path) := rfl

theorem cancelled_save_no_effects (old : String) : saveToPath old "" = pure false := rfl

private theorem byteArray_beq_iff (a b : ByteArray) : (a == b) = true ↔ a = b := by
  change (a.data == b.data) = true ↔ a = b
  simp [ByteArray.ext_iff]

local instance : LawfulBEq ByteArray where
  eq_of_beq := fun h => (byteArray_beq_iff _ _).mp h
  rfl := (byteArray_beq_iff _ _).mpr rfl

theorem detected_conflict_no_write (path : String) (expected observed : Option ByteArray)
    (bytes : ByteArray) (h : observed ≠ expected) : finishSave path expected observed bytes =
      (throw (IO.userError "File changed on disk. Use Save As to keep both versions.") : IO Bool) := by
  simp [finishSave, h]
  rfl


private theorem deviations_fold (xs : List Rat) (start avg : Rat) :
    xs.foldl (fun a q => a+(q-avg)*(q-avg)) start =
      start + sumSpec (xs.map fun q => (q-avg)*(q-avg)) := by
  induction xs generalizing start with
  | nil => simp [sumSpec, Rat.add_zero]
  | cons x xs ih => simp [List.foldl, sumSpec, ih, Rat.add_assoc]

/-- Population variance: mean squared deviation from the exact mean. -/
theorem population_variance_correct (xs : List Rat) (h : xs ≠ []) :
    MathFunctions.apply "VAR.P" xs = .ok (
      let avg := sumSpec xs / Rat.ofInt (Int.ofNat xs.length)
      sumSpec (xs.map fun q => (q-avg)*(q-avg)) / Rat.ofInt (Int.ofNat xs.length)) := by
  simp [MathFunctions.apply, h, sum_fold, deviations_fold, Rat.zero_add,
    show "VAR.P".endsWith ".P" = true from by
      rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_iff]
      decide]

/-- Sample variance uses n-1; a sample must have at least two numbers. -/
theorem sample_variance_correct (xs : List Rat) (h : 2 ≤ xs.length) :
    MathFunctions.apply "VAR.S" xs = .ok (
      let avg := sumSpec xs / Rat.ofInt (Int.ofNat xs.length)
      sumSpec (xs.map fun q => (q-avg)*(q-avg)) / Rat.ofInt (Int.ofNat (xs.length-1))) := by
  simp [MathFunctions.apply, show ¬ xs.length ≤ 1 by omega,
    sum_fold, deviations_fold, Rat.zero_add,
    show "VAR.S".endsWith ".P" = false from by
      rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_eq_false_iff]
      decide]

theorem variance_alias (xs : List Rat) :
    MathFunctions.apply "VAR" xs = MathFunctions.apply "VAR.S" xs := by
  simp [MathFunctions.apply, show "VAR".endsWith ".P" = false from by
      rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_eq_false_iff]
      decide,
    show "VAR.S".endsWith ".P" = false from by
      rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_eq_false_iff]
      decide]

theorem sample_variance_too_small (xs : List Rat) (h : xs.length ≤ 1) :
    MathFunctions.apply "VAR.S" xs = .error "#DIV/0!" := by
  simp [MathFunctions.apply, h, show "VAR.S".endsWith ".P" = false from by
      rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_eq_false_iff]
      decide]

-- IFERROR returns the successful first result; failure evaluates the fallback
-- with the original post-tick budget (StateT's documented rollback semantics).
@[simp] private theorem run_catch {α : Type} (x : Eval α) (f : String → Eval α) (n : Nat) :
    (tryCatch x f).run n =
      (match x.run n with | .ok v => .ok v | .error e => (f e).run n) := by
  change Except.tryCatch (x n) (fun e => f e n) =
    (match x n with | .ok v => .ok v | .error e => f e n)
  cases x n <;> rfl

theorem iferror_success (fuel n k : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (si : Nat) (a fallback : Phase2.Expr) (v : Phase2.Value)
    (h : (Phase2.evalExpr fuel b seen si a).run n = .ok (v,k)) :
    (Phase2.evalExpr (fuel+1) b seen si (.call "IFERROR" [a,fallback])).run (n+1) = .ok (v,k) := by
  rw [Phase2.evalExpr]
  simp [tick_succ, h]

theorem iferror_failure (fuel n : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (si : Nat) (a fallback : Phase2.Expr) (error : String)
    (h : (Phase2.evalExpr fuel b seen si a).run n = .error error) :
    (Phase2.evalExpr (fuel+1) b seen si (.call "IFERROR" [a,fallback])).run (n+1) =
      (Phase2.evalExpr fuel b seen si fallback).run n := by
  rw [Phase2.evalExpr]
  simp [tick_succ, h]


/-- UTF-8 adds no loss to any serialized native document, including Unicode. -/
theorem native_utf8_roundtrip (text : String) :
    String.fromUTF8? text.toUTF8 = some text := by
  simp [String.fromUTF8?, String.isValidUTF8, String.fromUTF8]

theorem native_invalid_utf8_rejected (bytes : ByteArray) (h : ¬ bytes.IsValidUTF8) :
    NativePersistence.decodeBytes bytes = .error "Native file must be UTF-8." := by
  simp [NativePersistence.decodeBytes, String.fromUTF8?, h]

/-- Every byte sequence accepted by the production native serializer reloads
    with exactly the same persisted fields and active sheet. No JSON round-trip
    axiom is assumed: the decoder is actually run before bytes can be emitted. -/
theorem native_accepted_roundtrip (book : Phase2.Book) (active : Nat) (bytes : ByteArray)
    (h : NativePersistence.encodeChecked book active = .ok bytes) :
    ∃ restored tab, NativePersistence.decodeBytes bytes = .ok (restored,tab) ∧
      NativePersistence.capture restored tab = NativePersistence.capture book active := by
  unfold NativePersistence.encodeChecked at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i restored tab hd
    split at h
    · rename_i same
      cases h
      exact ⟨restored,tab,hd,same⟩
    · contradiction

theorem native_rejects_decode_failure (book : Phase2.Book) (active : Nat) (message : String)
    (h : NativePersistence.decodeBytes (Phase2.encodeBook book active).toUTF8 = .error message) :
    NativePersistence.encodeChecked book active = .error ("Native save verification failed: "++message) := by
  unfold NativePersistence.encodeChecked
  dsimp only
  rw [h]

theorem native_rejects_information_loss (book restored : Phase2.Book) (active tab : Nat)
    (h : NativePersistence.decodeBytes (Phase2.encodeBook book active).toUTF8 = .ok (restored,tab))
    (different : NativePersistence.capture restored tab ≠ NativePersistence.capture book active) :
    NativePersistence.encodeChecked book active =
      .error "Native save verification failed: the encoded workbook would lose information." := by
  unfold NativePersistence.encodeChecked
  dsimp only
  rw [h]
  dsimp only
  simp only [ite_eq_right different]

/-- The physical file may be read from another location; only its unchanged
    bytes matter here. Filesystem durability and concurrent writers are outside
    this pure decoding theorem. -/
theorem native_reload_identical_bytes (book : Phase2.Book) (active : Nat)
    (written readBack : ByteArray)
    (saved : NativePersistence.encodeChecked book active = .ok written)
    (disk : readBack = written) :
    ∃ restored tab, NativePersistence.decodeBytes readBack = .ok (restored,tab) ∧
      NativePersistence.capture restored tab = NativePersistence.capture book active := by
  subst readBack
  exact native_accepted_roundtrip book active written saved

/-- The actual native byte producer passes through the checked serializer. -/
theorem native_bytes_use_checked_serializer (m : Phase2.Model) (delimiter : Char) (created : Bool)
    (path : String) (ext : FileFormats.extension path = "lcalc") :
    FileFormats.bytes m path delimiter created =
      IO.ofExcept (NativePersistence.encodeChecked m.book m.active) := by
  simp [FileFormats.bytes, ext]

/-- The real calculation adapter only returns a value or an IO error. Neither
    branch invokes an IO primitive. Native externs and rendering are excluded. -/
theorem calculation_adapter_is_effect_free (book : Phase2.Book) (sheet cell : Nat) :
    unwrap (Phase2.cellValue book sheet cell) =
      match Phase2.cellValue book sheet cell with
      | .ok v => (pure v : IO Phase2.Value)
      | .error e => throw (IO.userError e) := by
  cases Phase2.cellValue book sheet cell <;> rfl

theorem native_read_success_is_pure (path : String) (bytes : ByteArray) (book : Phase2.Book) (active : Nat)
    (ext : FileFormats.extension path = "lcalc")
    (decoded : NativePersistence.decodeBytes bytes = .ok (book,active)) :
    FileFormats.read path bytes = pure ({book:=book,active:=active} : FileFormats.Opened) := by
  simp [FileFormats.read, FileFormats.readable, ext, decoded, IO.ofExcept]
  rfl

theorem native_read_error_is_effect_free (path : String) (bytes : ByteArray) (message : String)
    (ext : FileFormats.extension path = "lcalc")
    (decoded : NativePersistence.decodeBytes bytes = .error message) :
    FileFormats.read path bytes = throw (IO.userError message) := by
  simp [FileFormats.read, FileFormats.readable, ext, decoded, IO.ofExcept]
  rfl

/-- Failure at the real serializer boundary cannot reach the disk check or write. -/
theorem native_encoding_failure_no_write (m : Phase2.Model) (path message : String)
    (expected : Option ByteArray) (delimiter : Char) (ours : Bool)
    (ext : FileFormats.extension path = "lcalc")
    (failed : NativePersistence.encodeChecked m.book m.active = .error message) :
    encodeThenSave m path expected delimiter ours = throw (IO.userError message) := by
  unfold encodeThenSave
  rw [native_bytes_use_checked_serializer m delimiter ours path ext, failed]
  rfl

/-- The public read path, not just an isolated decoder, recovers accepted bytes. -/
theorem native_public_read_roundtrip (book : Phase2.Book) (active : Nat) (bytes : ByteArray)
    (path : String) (ext : FileFormats.extension path = "lcalc")
    (accepted : NativePersistence.encodeChecked book active = .ok bytes) :
    ∃ restored tab, FileFormats.read path bytes = pure ({book:=restored,active:=tab} : FileFormats.Opened) ∧
      NativePersistence.capture restored tab = NativePersistence.capture book active := by
  obtain ⟨restored,tab,decoded,same⟩ := native_accepted_roundtrip book active bytes accepted
  exact ⟨restored,tab,native_read_success_is_pure path bytes restored tab ext decoded,same⟩



end LeanCalcProofs
