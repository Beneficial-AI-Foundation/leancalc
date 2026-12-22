import SPECS.LeanCalcSpec
import Std.Data.TreeMap.Lemmas
import Init.Data.String.Lemmas

/- Kernel-checked properties of production LeanCalc definitions.
   These do not certify native code, the OS, or all spreadsheet features. -/
-- Named premises in the component contracts document their assumptions.
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace LeanCalcProofs

-- Specifications are ordinary definitions (`def`), so that specs.csv can name them.
-- Inside this proof file they unfold automatically, which lets a proved
-- specification be used directly as a rewriting rule in later proofs.
-- (Lean asks for this option when reducibility is changed outside the defining file;
-- it is local to this file and affects no statement, only how proofs are found.
-- It is set for the whole file rather than with `in`, so that VeriLib's certificate
-- worker can read the `attribute` command on its own.)
set_option allowUnsafeReducibility true
attribute [local reducible]
  LeanCalcSpec.eval_number LeanCalcSpec.abs_matches_rational_abs LeanCalcSpec.extract_size
  LeanCalcSpec.save_file_decomposition LeanCalcSpec.discard_prompt_decomposition
  LeanCalcSpec.native_accepted_roundtrip LeanCalcSpec.native_bytes_use_checked_serializer
  LeanCalcSpec.native_read_success_is_pure LeanCalcSpec.tick_succ LeanCalcSpec.plain_arithmetic_is_exact
  LeanCalcSpec.if_calculates_only_chosen_part LeanCalcSpec.iferror_uses_fallback_only_on_error LeanCalcSpec.eval_error
  LeanCalcSpec.absolute_value_properties LeanCalcSpec.sign_value LeanCalcSpec.not_value
  LeanCalcSpec.int_rounds_down LeanCalcSpec.mod_gives_remainder_with_divisor_sign LeanCalcSpec.quotient_drops_fraction
  LeanCalcSpec.saverage_correct LeanCalcSpec.product_correct LeanCalcSpec.sumsq_correct
  LeanCalcSpec.population_variance_correct LeanCalcSpec.sample_variance_correct
  LeanCalcSpec.var_equals_var_s LeanCalcSpec.cell_write_integrity LeanCalcSpec.undo_redo_restore
  LeanCalcSpec.changed_edit_clears_redo LeanCalcSpec.empty_undo_redo LeanCalcSpec.new_sheet_cells_are_empty
  LeanCalcSpec.dense_size LeanCalcSpec.saved_lcalc_reopens_identically
  LeanCalcSpec.lossy_lcalc_save_is_refused LeanCalcSpec.native_text_preservation
  LeanCalcSpec.plain_arithmetic_ignores_rest_of_workbook LeanCalcSpec.no_camera_or_microphone_capture
  LeanCalcSpec.calculation_results_no_effects LeanCalcSpec.native_read_error_is_effect_free
  LeanCalcSpec.detected_conflict_no_write LeanCalcSpec.failed_lcalc_check_writes_nothing
  LeanCalcSpec.cancelled_save_no_effects LeanCalcSpec.declining_save_prompt_saves_nothing
  LeanCalcSpec.single_step_moves_stay_inside_sheet LeanCalcSpec.resolved_indices_bounded
  LeanCalcSpec.write_outside LeanCalcSpec.extraction_bounds LeanCalcSpec.valid_cell_contract
  LeanCalcSpec.undo_keeps_at_most_100_states LeanCalcSpec.exhausted_limits_report_limit_error
  LeanCalcSpec.nonexistent_cell_reports_ref_error LeanCalcSpec.circular_reference_reports_cycle LeanCalcSpec.division_zero_errors
  LeanCalcSpec.abs_and_mod_reject_wrong_input_count LeanCalcSpec.round_rejects_over_100_places
  LeanCalcSpec.fact_rejects_out_of_range_input LeanCalcSpec.log_rejects_invalid_inputs
  LeanCalcSpec.sample_variance_too_small
open LeanCalcSpec

-- Storage and bounds.
theorem new_sheet_cells_are_empty : LeanCalcSpec.new_sheet_cells_are_empty := by
  unfold LeanCalcSpec.new_sheet_cells_are_empty
  intro size i
  simp [Sheet.blank, Sheet.get]

private theorem write_size :
    ∀ (s : Sheet) (i : Nat) (v : String),
    (s.setIfInBounds i v).size = s.size := by
  intro s i v
  unfold Sheet.setIfInBounds
  split <;> simp only

theorem write_outside : LeanCalcSpec.write_outside := by
  unfold LeanCalcSpec.write_outside
  intro s i v h
  simp [Sheet.setIfInBounds, h]

private theorem read_write :
    ∀ (s : Sheet) (i : Nat) (v : String) (h : i < s.size),
    (s.setIfInBounds i v).get i = v := by
  intro s i v h
  simp [Sheet.setIfInBounds, Nat.not_le.mpr h, Sheet.get]
  split <;> simp_all

private theorem read_other :
    ∀ (s : Sheet) (i j : Nat) (v : String) (h : j ≠ i),
    (s.setIfInBounds i v).get j = s.get j := by
  intro s i j v h
  unfold Sheet.setIfInBounds
  split
  · rfl
  · split <;> simp [Sheet.get, Std.TreeMap.getElem?_erase,
      Std.TreeMap.getElem?_insert, h, Ne.symm h]

theorem extract_size : LeanCalcSpec.extract_size := by
  unfold LeanCalcSpec.extract_size
  intro s first last
  rfl

private theorem extract_bounded :
    ∀ (s : Sheet) (first last : Nat),
    (s.extract first last).size ≤ s.size ∧
    (s.extract first last).size ≤ last-first := by
  intro s first last
  simp only [extract_size]
  omega

private theorem extract_reversed :
    ∀ (s : Sheet) (first last : Nat) (h : last ≤ first),
    (s.extract first last).size = 0 := by
  intro s first last h
  simp only [extract_size]
  omega

theorem dense_size : LeanCalcSpec.dense_size := by
  unfold LeanCalcSpec.dense_size
  intro s
  simp [Sheet.toArray, Sheet.toList]

theorem valid_cell_contract : LeanCalcSpec.valid_cell_contract := by
  unfold LeanCalcSpec.valid_cell_contract
  intro s
  simp [Phase2.validCell]

theorem single_step_moves_stay_inside_sheet : LeanCalcSpec.single_step_moves_stay_inside_sheet := by
  unfold LeanCalcSpec.single_step_moves_stay_inside_sheet
  intro i size direction hi hrows
  unfold moveCell
  split <;> first | (split <;> omega) | omega

-- Evaluation limits and terminal values.
private theorem tick_zero :
    tick.run 0 = .error "#LIMIT!" := by
  rfl

theorem tick_succ : LeanCalcSpec.tick_succ := by
  unfold LeanCalcSpec.tick_succ
  intro budget
  rfl

private theorem eval_depth_zero :
    ∀ (b : Phase2.Book) (seen : List (Nat × Nat)) (si i budget : Nat),
    (Phase2.eval 0 b seen si i).run budget = .error "#LIMIT!" := by
  intro b seen si i budget
  rfl

private theorem expr_depth_zero :
    ∀ (b : Phase2.Book) (seen : List (Nat × Nat)) (si budget : Nat)
    (e : Phase2.Expr),
    (Phase2.evalExpr 0 b seen si e).run budget = .error "#LIMIT!" := by
  intro b seen si budget e
  rfl

private theorem expr_budget_zero :
    ∀ (fuel : Nat) (b : Phase2.Book) (seen : List (Nat × Nat))
    (si : Nat) (e : Phase2.Expr),
    (Phase2.evalExpr fuel b seen si e).run 0 = .error "#LIMIT!" := by
  intro fuel b seen si e
  cases fuel <;> rfl

theorem eval_number : LeanCalcSpec.eval_number := by
  unfold LeanCalcSpec.eval_number
  intro fuel budget b seen si q
  rfl

theorem eval_error : LeanCalcSpec.eval_error := by
  unfold LeanCalcSpec.eval_error
  intro fuel budget b seen si error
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


/-- Universal correctness and exact work accounting for arbitrarily nested expressions. -/
theorem plain_arithmetic_is_exact : LeanCalcSpec.plain_arithmetic_is_exact := by
  unfold LeanCalcSpec.plain_arithmetic_is_exact
  intro e q depth cost h b seen si fuel budget hf hb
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
theorem plain_arithmetic_ignores_rest_of_workbook : LeanCalcSpec.plain_arithmetic_ignores_rest_of_workbook := by
  unfold LeanCalcSpec.plain_arithmetic_ignores_rest_of_workbook
  intro e q depth cost h b₁ b₂ seen₁ seen₂ si₁ si₂ fuel budget hf hb
  rw [plain_arithmetic_is_exact h b₁ seen₁ si₁ fuel budget hf hb,
      plain_arithmetic_is_exact h b₂ seen₂ si₂ fuel budget hf hb]

/-- The engine's adapter requests no effect on a successful exact evaluation.
This is not a theorem about rendering, clipboard, or the whole event handler. -/
private theorem exact_io_no_effects :
    ∀ {e q depth cost} (h : Exact e q depth cost)
    (b : Phase2.Book) (seen : List (Nat × Nat)) (si fuel budget : Nat)
    (hf : depth ≤ fuel) (hb : cost ≤ budget),
    unwrap ((Phase2.evalExpr fuel b seen si e).run' budget) =
      (pure (.number q) : Engine Phase2.Value) := by
  intro e q depth cost h b seen si fuel budget hf hb
  have he := plain_arithmetic_is_exact h b seen si fuel budget hf hb
  change Phase2.evalExpr fuel b seen si e budget = _ at he
  unfold StateT.run'
  rw [he]
  rfl

-- IF is lazy: the other branch may be any expression, including an error.
private theorem if_zero_lazy :
    ∀ (fuel n k : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (si : Nat) (condition yes no : Phase2.Expr)
    (h : (Phase2.evalExpr fuel b seen si condition).run n = .ok (.number 0,k)),
    (Phase2.evalExpr (fuel+1) b seen si (.call "IF" [condition,yes,no])).run (n+1) =
      (Phase2.evalExpr fuel b seen si no).run k := by
  intro fuel n k b seen si condition yes no h
  rw [Phase2.evalExpr]
  simp [tick_succ, h, Phase2.number]

private theorem if_nonzero_lazy :
    ∀ (fuel n k : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (si : Nat) (condition yes no : Phase2.Expr) (q : Rat)
    (hq : q ≠ 0)
    (h : (Phase2.evalExpr fuel b seen si condition).run n = .ok (.number q,k)),
    (Phase2.evalExpr (fuel+1) b seen si (.call "IF" [condition,yes,no])).run (n+1) =
      (Phase2.evalExpr fuel b seen si yes).run k := by
  intro fuel n k b seen si condition yes no q hq h
  rw [Phase2.evalExpr]
  simp [tick_succ, h, hq, Phase2.number]

private theorem division_by_zero :
    ∀ (fuel n k l : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (si : Nat) (a c : Phase2.Expr) (x : Rat)
    (ha : (Phase2.evalExpr fuel b seen si a).run n = .ok (.number x,k))
    (hc : (Phase2.evalExpr fuel b seen si c).run k = .ok (.number 0,l)),
    (Phase2.evalExpr (fuel+1) b seen si (.bin "/" a c)).run (n+1) = .error "#DIV/0!" := by
  intro fuel n k l b seen si a c x ha hc
  rw [Phase2.evalExpr]
  simp [tick_succ, ha, hc, Phase2.number]

-- Reference resolution proves both indices lie inside actual storage.
theorem resolved_indices_bounded : LeanCalcSpec.resolved_indices_bounded := by
  unfold LeanCalcSpec.resolved_indices_bounded
  intro b context si i r h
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
private theorem undo_empty :
    ∀ (m : Phase2.Model) (h : m.undo = []),
    Phase2.undoModel m = m := by
  intro m h
  simp [Phase2.undoModel, h]

private theorem redo_empty :
    ∀ (m : Phase2.Model) (h : m.redo = []),
    Phase2.redoModel m = m := by
  intro m h
  simp [Phase2.redoModel, h]

private theorem undo_then_redo_snapshot :
    ∀ (m : Phase2.Model) (s : Phase2.Snapshot)
    (rest : List Phase2.Snapshot) (h : m.undo = s::rest),
    (Phase2.redoModel (Phase2.undoModel m)).toSnapshot = m.toSnapshot := by
  intro m s rest h
  simp [Phase2.undoModel, Phase2.redoModel, h]

private theorem redo_then_undo_snapshot :
    ∀ (m : Phase2.Model) (s : Phase2.Snapshot)
    (rest : List Phase2.Snapshot) (h : m.redo = s::rest),
    (Phase2.undoModel (Phase2.redoModel m)).toSnapshot = m.toSnapshot := by
  intro m s rest h
  simp [Phase2.undoModel, Phase2.redoModel, h]

theorem changed_edit_clears_redo : LeanCalcSpec.changed_edit_clears_redo := by
  unfold LeanCalcSpec.changed_edit_clears_redo
  intro m b active h
  simp [Phase2.updateBook, h]

theorem undo_keeps_at_most_100_states : LeanCalcSpec.undo_keeps_at_most_100_states := by
  unfold LeanCalcSpec.undo_keeps_at_most_100_states
  intro m b active h
  simp [Phase2.updateBook, h]
  omega


-- Proof-only relationships between implementation folds and the SPECS definitions.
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

private theorem absolute_value :
    ∀ (q : Rat),
    MathFunctions.apply "ABS" [q] =
    .ok (if q < 0 then -q else q) := by
  intro q
  simp [MathFunctions.apply, MathFunctions.absQ]

theorem sign_value : LeanCalcSpec.sign_value := by
  unfold LeanCalcSpec.sign_value
  intro q
  simp [MathFunctions.apply]

theorem not_value : LeanCalcSpec.not_value := by
  unfold LeanCalcSpec.not_value
  intro q
  simp [MathFunctions.apply]

theorem int_rounds_down : LeanCalcSpec.int_rounds_down := by
  unfold LeanCalcSpec.int_rounds_down
  intro q
  simp [MathFunctions.apply]

theorem mod_gives_remainder_with_divisor_sign : LeanCalcSpec.mod_gives_remainder_with_divisor_sign := by
  unfold LeanCalcSpec.mod_gives_remainder_with_divisor_sign
  intro x y hy
  simp [MathFunctions.apply, hy]

private theorem mod_zero_error :
    ∀ (x : Rat),
    MathFunctions.apply "MOD" [x,0] = .error "#DIV/0!" := by
  intro x
  simp [MathFunctions.apply]

theorem quotient_drops_fraction : LeanCalcSpec.quotient_drops_fraction := by
  unfold LeanCalcSpec.quotient_drops_fraction
  intro x y hy
  simp [MathFunctions.apply, hy]

private theorem quotient_zero_error :
    ∀ (x : Rat),
    MathFunctions.apply "QUOTIENT" [x,0] = .error "#DIV/0!" := by
  intro x
  simp [MathFunctions.apply]

theorem saverage_correct : LeanCalcSpec.saverage_correct := by
  unfold LeanCalcSpec.saverage_correct
  intro xs
  simp [MathFunctions.apply, sum_fold, Rat.zero_add]

theorem product_correct : LeanCalcSpec.product_correct := by
  unfold LeanCalcSpec.product_correct
  intro xs
  simp [MathFunctions.apply, product_fold]

theorem sumsq_correct : LeanCalcSpec.sumsq_correct := by
  unfold LeanCalcSpec.sumsq_correct
  intro xs
  simp [MathFunctions.apply, squares_fold, Rat.zero_add]


theorem discard_prompt_decomposition : LeanCalcSpec.discard_prompt_decomposition := by
  unfold LeanCalcSpec.discard_prompt_decomposition
  rfl

private theorem cancel_prompt_no_effects :
    ∀ (answer : String) (hy : answer ≠ "yes") (hn : answer ≠ "no"),
    discardDecision answer = pure false := by
  intro answer hy hn
  simp [discardDecision, hy]
  rw [show (answer == "no") = false from beq_eq_false_iff_ne.mpr hn]

private theorem discard_prompt_no_save :
    discardDecision "no" = pure true := by
  rfl


theorem abs_matches_rational_abs : LeanCalcSpec.abs_matches_rational_abs := by
  unfold LeanCalcSpec.abs_matches_rational_abs
  intro q
  unfold MathFunctions.absQ
  split
  · exact (Rat.abs_of_nonpos (Rat.le_of_lt ‹q < 0›)).symm
  · exact (Rat.abs_of_nonneg (Rat.not_lt.mp ‹¬q < 0›)).symm

private theorem abs_nonnegative :
    ∀ (q : Rat),
    0 ≤ MathFunctions.absQ q := by
  intro q
  rw [abs_matches_rational_abs]
  exact Rat.abs_nonneg

private theorem abs_negation_invariant :
    ∀ (q : Rat),
    MathFunctions.absQ (-q) = MathFunctions.absQ q := by
  intro q
  simp [abs_matches_rational_abs]

private theorem abs_wrong_arity :
    ∀ (xs : List Rat) (h : xs.length ≠ 1),
    MathFunctions.apply "ABS" xs = .error "#VALUE!" := by
  intro xs h
  simp [MathFunctions.apply, h]

private theorem mod_wrong_arity :
    ∀ (xs : List Rat) (h : xs.length ≠ 2),
    MathFunctions.apply "MOD" xs = .error "#VALUE!" := by
  intro xs h
  simp [MathFunctions.apply, h]

theorem round_rejects_over_100_places : LeanCalcSpec.round_rejects_over_100_places := by
  unfold LeanCalcSpec.round_rejects_over_100_places
  intro x digits h
  simp [MathFunctions.apply, h]

theorem fact_rejects_out_of_range_input : LeanCalcSpec.fact_rejects_out_of_range_input := by
  unfold LeanCalcSpec.fact_rejects_out_of_range_input
  intro x h
  simp [MathFunctions.apply, h]

theorem log_rejects_invalid_inputs : LeanCalcSpec.log_rejects_invalid_inputs := by
  unfold LeanCalcSpec.log_rejects_invalid_inputs
  intro x base h
  rcases h with h | h | h <;> simp [MathFunctions.apply, h]

private theorem power_zero_negative :
    ∀ (y : Rat) (h : y < 0),
    MathFunctions.power 0 y = .error "#DIV/0!" := by
  intro y h
  simp [MathFunctions.power, h]

-- A visible error is returned before attempting to read an invalid cell.
private theorem eval_invalid_sheet :
    ∀ (fuel budget si i : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (h : b.size ≤ si),
    (Phase2.eval (fuel+1) b seen si i).run (budget+1) = .error "#REF!" := by
  intro fuel budget si i b seen h
  rw [Phase2.eval]
  simp [tick_succ, h]

private theorem eval_invalid_cell :
    ∀ (fuel budget si i : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (h : b[si]!.cells.size ≤ i),
    (Phase2.eval (fuel+1) b seen si i).run (budget+1) = .error "#REF!" := by
  intro fuel budget si i b seen h
  rw [Phase2.eval]
  simp [tick_succ, h]

theorem circular_reference_reports_cycle : LeanCalcSpec.circular_reference_reports_cycle := by
  unfold LeanCalcSpec.circular_reference_reports_cycle
  intro fuel budget si i b seen hs hi h
  rw [Phase2.eval]
  simp [tick_succ, Nat.not_le.mpr hs, Nat.not_le.mpr hi, h]


-- These equalities refer directly to the current production save functions.
theorem save_file_decomposition : LeanCalcSpec.save_file_decomposition := by
  unfold LeanCalcSpec.save_file_decomposition
  intro saveAs
  rfl

theorem cancelled_save_no_effects : LeanCalcSpec.cancelled_save_no_effects := by
  unfold LeanCalcSpec.cancelled_save_no_effects
  intro old
  rfl

private theorem byteArray_beq_iff (a b : ByteArray) : (a == b) = true ↔ a = b := by
  change (a.data == b.data) = true ↔ a = b
  simp [ByteArray.ext_iff]

local instance : LawfulBEq ByteArray where
  eq_of_beq := fun h => (byteArray_beq_iff _ _).mp h
  rfl := (byteArray_beq_iff _ _).mpr rfl

theorem detected_conflict_no_write : LeanCalcSpec.detected_conflict_no_write := by
  unfold LeanCalcSpec.detected_conflict_no_write
  intro path expected observed bytes h
  simp [finishSave, h]
  rfl


private theorem deviations_fold (xs : List Rat) (start avg : Rat) :
    xs.foldl (fun a q => a+(q-avg)*(q-avg)) start =
      start + sumSpec (xs.map fun q => (q-avg)*(q-avg)) := by
  induction xs generalizing start with
  | nil => simp [sumSpec, Rat.add_zero]
  | cons x xs ih => simp [List.foldl, sumSpec, ih, Rat.add_assoc]

/-- Population variance: mean squared deviation from the exact mean. -/
theorem population_variance_correct : LeanCalcSpec.population_variance_correct := by
  unfold LeanCalcSpec.population_variance_correct
  intro xs h
  simp [MathFunctions.apply, h, sum_fold, deviations_fold, Rat.zero_add,
    show "VAR.P".endsWith ".P" = true from by
      rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_iff]
      decide]

/-- Sample variance uses n-1; a sample must have at least two numbers. -/
theorem sample_variance_correct : LeanCalcSpec.sample_variance_correct := by
  unfold LeanCalcSpec.sample_variance_correct
  intro xs h
  simp [MathFunctions.apply, show ¬ xs.length ≤ 1 by omega,
    sum_fold, deviations_fold, Rat.zero_add,
    show "VAR.S".endsWith ".P" = false from by
      rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_eq_false_iff]
      decide]

theorem var_equals_var_s : LeanCalcSpec.var_equals_var_s := by
  unfold LeanCalcSpec.var_equals_var_s
  intro xs
  simp [MathFunctions.apply, show "VAR".endsWith ".P" = false from by
      rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_eq_false_iff]
      decide,
    show "VAR.S".endsWith ".P" = false from by
      rw [String.endsWith_eq_endsWith_toSlice, String.Slice.endsWith_string_eq_false_iff]
      decide]

theorem sample_variance_too_small : LeanCalcSpec.sample_variance_too_small := by
  unfold LeanCalcSpec.sample_variance_too_small
  intro xs h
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

private theorem iferror_success :
    ∀ (fuel n k : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (si : Nat) (a fallback : Phase2.Expr) (v : Phase2.Value)
    (h : (Phase2.evalExpr fuel b seen si a).run n = .ok (v,k)),
    (Phase2.evalExpr (fuel+1) b seen si (.call "IFERROR" [a,fallback])).run (n+1) = .ok (v,k) := by
  intro fuel n k b seen si a fallback v h
  rw [Phase2.evalExpr]
  simp [tick_succ, h]

private theorem iferror_failure :
    ∀ (fuel n : Nat) (b : Phase2.Book)
    (seen : List (Nat × Nat)) (si : Nat) (a fallback : Phase2.Expr) (error : String)
    (h : (Phase2.evalExpr fuel b seen si a).run n = .error error),
    (Phase2.evalExpr (fuel+1) b seen si (.call "IFERROR" [a,fallback])).run (n+1) =
      (Phase2.evalExpr fuel b seen si fallback).run n := by
  intro fuel n b seen si a fallback error h
  rw [Phase2.evalExpr]
  simp [tick_succ, h]


/-- UTF-8 adds no loss to any serialized native document, including Unicode. -/
private theorem native_utf8_roundtrip :
    ∀ (text : String),
    String.fromUTF8? text.toUTF8 = some text := by
  intro text
  simp [String.fromUTF8?, String.isValidUTF8, String.fromUTF8]

private theorem native_invalid_utf8_rejected :
    ∀ (bytes : ByteArray) (h : ¬ bytes.IsValidUTF8),
    NativePersistence.decodeBytes bytes = .error "Native file must be UTF-8." := by
  intro bytes h
  simp [NativePersistence.decodeBytes, String.fromUTF8?, h]

/-- Every byte sequence accepted by the production native serializer reloads
    with exactly the same persisted fields and active sheet. No JSON round-trip
    axiom is assumed: the decoder is actually run before bytes can be emitted. -/
theorem native_accepted_roundtrip : LeanCalcSpec.native_accepted_roundtrip := by
  unfold LeanCalcSpec.native_accepted_roundtrip
  intro book active bytes h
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

private theorem native_rejects_decode_failure :
    ∀ (book : Phase2.Book) (active : Nat) (message : String)
    (h : NativePersistence.decodeBytes (Phase2.encodeBook book active).toUTF8 = .error message),
    NativePersistence.encodeChecked book active = .error ("Native save verification failed: "++message) := by
  intro book active message h
  unfold NativePersistence.encodeChecked
  dsimp only
  rw [h]

private theorem native_rejects_information_loss :
    ∀ (book restored : Phase2.Book) (active tab : Nat)
    (h : NativePersistence.decodeBytes (Phase2.encodeBook book active).toUTF8 = .ok (restored,tab))
    (different : NativePersistence.capture restored tab ≠ NativePersistence.capture book active),
    NativePersistence.encodeChecked book active =
      .error "Native save verification failed: the encoded workbook would lose information." := by
  intro book restored active tab h different
  unfold NativePersistence.encodeChecked
  dsimp only
  rw [h]
  dsimp only
  simp only [ite_eq_right different]

/-- The physical file may be read from another location; only its unchanged
    bytes matter here. Filesystem durability and concurrent writers are outside
    this pure decoding theorem. -/
private theorem native_reload_identical_bytes :
    ∀ (book : Phase2.Book) (active : Nat)
    (written readBack : ByteArray)
    (saved : NativePersistence.encodeChecked book active = .ok written)
    (disk : readBack = written),
    ∃ restored tab, NativePersistence.decodeBytes readBack = .ok (restored,tab) ∧
      NativePersistence.capture restored tab = NativePersistence.capture book active := by
  intro book active written readBack saved disk
  subst readBack
  exact native_accepted_roundtrip book active written saved

/-- The actual native byte producer passes through the checked serializer. -/
theorem native_bytes_use_checked_serializer : LeanCalcSpec.native_bytes_use_checked_serializer := by
  unfold LeanCalcSpec.native_bytes_use_checked_serializer
  intro m delimiter created path ext
  simp [FileFormats.bytes, ext]

/-- The calculation adapter only returns a value or refuses with a message.
    Neither branch requests an effect. Rendering is excluded. -/
private theorem calculation_adapter_is_effect_free :
    ∀ (book : Phase2.Book) (sheet cell : Nat),
    unwrap (Phase2.cellValue book sheet cell) =
      match Phase2.cellValue book sheet cell with
      | .ok v => (pure v : Engine Phase2.Value)
      | .error e => Engine.fail e := by
  intro book sheet cell
  cases Phase2.cellValue book sheet cell <;> rfl

theorem native_read_success_is_pure : LeanCalcSpec.native_read_success_is_pure := by
  unfold LeanCalcSpec.native_read_success_is_pure
  intro path bytes book active ext decoded
  simp [FileFormats.read, FileFormats.readable, ext, decoded, unwrap]

theorem native_read_error_is_effect_free : LeanCalcSpec.native_read_error_is_effect_free := by
  unfold LeanCalcSpec.native_read_error_is_effect_free
  intro path bytes message ext decoded
  simp [FileFormats.read, FileFormats.readable, ext, decoded, unwrap]
  rfl

/-- Failure at the real serializer boundary cannot reach the disk check or write. -/
theorem failed_lcalc_check_writes_nothing : LeanCalcSpec.failed_lcalc_check_writes_nothing := by
  unfold LeanCalcSpec.failed_lcalc_check_writes_nothing
  intro m path message expected delimiter ours ext failed
  unfold encodeThenSave
  rw [native_bytes_use_checked_serializer m delimiter ours path ext, failed]
  rfl

/-- The public read path, not just an isolated decoder, recovers accepted bytes. -/
private theorem native_public_read_roundtrip :
    ∀ (book : Phase2.Book) (active : Nat) (bytes : ByteArray)
    (path : String) (ext : FileFormats.extension path = "lcalc")
    (accepted : NativePersistence.encodeChecked book active = .ok bytes),
    ∃ restored tab, FileFormats.read path bytes = pure ({book:=restored,active:=tab} : FileFormats.Opened) ∧
      NativePersistence.capture restored tab = NativePersistence.capture book active := by
  intro book active bytes path ext accepted
  obtain ⟨restored,tab,decoded,same⟩ := native_accepted_roundtrip book active bytes accepted
  exact ⟨restored,tab,native_read_success_is_pure path bytes restored tab ext decoded,same⟩




-- Combined reader-facing contracts retain every original clause.
theorem calculation_results_no_effects : LeanCalcSpec.calculation_results_no_effects := by
  exact ⟨calculation_adapter_is_effect_free, exact_io_no_effects⟩

theorem declining_save_prompt_saves_nothing : LeanCalcSpec.declining_save_prompt_saves_nothing := by
  exact ⟨cancel_prompt_no_effects, discard_prompt_no_save⟩

theorem extraction_bounds : LeanCalcSpec.extraction_bounds := by
  exact ⟨extract_bounded, extract_reversed⟩

theorem exhausted_limits_report_limit_error : LeanCalcSpec.exhausted_limits_report_limit_error := by
  exact ⟨eval_depth_zero, expr_depth_zero, expr_budget_zero, tick_zero⟩

theorem nonexistent_cell_reports_ref_error : LeanCalcSpec.nonexistent_cell_reports_ref_error := by
  exact ⟨eval_invalid_sheet, eval_invalid_cell⟩

theorem division_zero_errors : LeanCalcSpec.division_zero_errors := by
  exact ⟨division_by_zero, mod_zero_error, quotient_zero_error, power_zero_negative⟩

theorem abs_and_mod_reject_wrong_input_count : LeanCalcSpec.abs_and_mod_reject_wrong_input_count := by
  exact ⟨abs_wrong_arity, mod_wrong_arity⟩

theorem absolute_value_properties : LeanCalcSpec.absolute_value_properties := by
  exact ⟨absolute_value, abs_nonnegative, abs_negation_invariant⟩

theorem if_calculates_only_chosen_part : LeanCalcSpec.if_calculates_only_chosen_part := by
  exact ⟨if_zero_lazy, if_nonzero_lazy⟩

theorem iferror_uses_fallback_only_on_error : LeanCalcSpec.iferror_uses_fallback_only_on_error := by
  exact ⟨iferror_success, iferror_failure⟩

theorem cell_write_integrity : LeanCalcSpec.cell_write_integrity := by
  exact ⟨read_write, read_other, write_size⟩

theorem empty_undo_redo : LeanCalcSpec.empty_undo_redo := by
  exact ⟨undo_empty, redo_empty⟩

theorem undo_redo_restore : LeanCalcSpec.undo_redo_restore := by
  exact ⟨undo_then_redo_snapshot, redo_then_undo_snapshot⟩

theorem saved_lcalc_reopens_identically : LeanCalcSpec.saved_lcalc_reopens_identically := by
  exact ⟨native_reload_identical_bytes, native_public_read_roundtrip⟩

theorem lossy_lcalc_save_is_refused : LeanCalcSpec.lossy_lcalc_save_is_refused := by
  exact ⟨native_rejects_information_loss, native_rejects_decode_failure⟩

theorem native_text_preservation : LeanCalcSpec.native_text_preservation := by
  exact ⟨native_utf8_roundtrip, native_invalid_utf8_rejected⟩

theorem no_camera_or_microphone_capture : LeanCalcSpec.no_camera_or_microphone_capture := by
  have denied : ∀ device, DevicePolicy.permitsCapture DevicePolicy.production device = false := by
    intro device
    cases device <;> decide
  refine ⟨⟨rfl, denied⟩, ?_⟩
  intro captures enforced
  constructor
  · intro member
    have allowed := enforced .camera member
    rw [denied] at allowed
    contradiction
  · intro member
    have allowed := enforced .microphone member
    rw [denied] at allowed
    contradiction


/-! ## Desired specs, first batch (12 December 2026) -/

theorem refused_command_changes_nothing : LeanCalcSpec.refused_command_changes_nothing := by
  unfold LeanCalcSpec.refused_command_changes_nothing
  refine ⟨?_, ?_⟩
  · intro state command message idle refused
    have same : ({state with pending := none} : State) = state := by
      cases state; simp_all
    simp only [step, idle, advance, same, refused]
  · intro state waiting answer message asked refused
    simp only [step, asked, advance, refused]

theorem waiting_command_changes_nothing : LeanCalcSpec.waiting_command_changes_nothing := by
  unfold LeanCalcSpec.waiting_command_changes_nothing
  intro state command answers told question waits
  simp only [advance, waits]

theorem recorded_change_is_one_undo_step : LeanCalcSpec.recorded_change_is_one_undo_step := by
  unfold LeanCalcSpec.recorded_change_is_one_undo_step
  intro m b active changed
  simp only [Phase2.updateBook, changed, Bool.false_eq_true, ite_false, true_and]
  cases hu : (m.toSnapshot :: m.undo).take 100 with
  | nil => simp at hu
  | cons head rest =>
    simp only [Phase2.undoModel, hu]
    simp at hu
    exact hu.1.symm

private theorem updateBook_undo (m : Phase2.Model) (b : Phase2.Book) (a : Nat) :
    LeanCalcSpec.UndoReverses m (Phase2.updateBook m b a) := by
  by_cases h : (b == m.book) = true
  · left; simp [Phase2.updateBook, h]
  · right
    exact (recorded_change_is_one_undo_step m b a (by simpa using h)).2

-- Works through an operation that either refuses or ends by recording its change.
local macro "recorded" h:ident : tactic => `(tactic| (
  simp only [bind, Except.bind, pure, Except.pure] at $h:ident
  repeat (split at $h:ident <;> try (simp [throw, throwThe, MonadExceptOf.throw] at $h:ident))
  all_goals (try (cases $h:ident; exact updateBook_undo _ _ _))))

private theorem pasteTable_undo (m after : Phase2.Model) (d : Nat) (t : Phase2.Table) (o : Option (Nat × Nat))
    (h : Phase2.pasteTable m d t o = .ok after) : LeanCalcSpec.UndoReverses m after := by
  unfold Phase2.pasteTable at h; recorded h

theorem every_edit_can_be_undone : LeanCalcSpec.every_edit_can_be_undone := by
  unfold LeanCalcSpec.every_edit_can_be_undone
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m i v
    unfold Phase2.editCell
    split
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact updateBook_undo _ _ _
  · intro m r; unfold Phase2.clearRect; exact updateBook_undo _ _ _
  · intro m r f; unfold Presentation.formatCells; exact updateBook_undo _ _ _
  · intro m c w a; unfold Presentation.columnStyle; exact updateBook_undo _ _ _
  · exact pasteTable_undo
  · intro m after r t o h
    unfold Phase2.pasteSelection at h; recorded h
    exact pasteTable_undo _ _ _ _ _ h
  · intro m after r d h; unfold Phase2.fillRect at h; recorded h
  · intro m after s r d h; unfold Phase2.moveRect at h; recorded h
  · intro m after a b p h; unfold Phase2.structureEdit at h; recorded h
  · intro m after t d h; unfold Phase2.importCSV at h; recorded h
  · intro m after r c d h; unfold Presentation.sortRows at h; recorded h
  · intro m after n h; unfold Phase2.addSheet at h; recorded h
  · intro m after n h
    unfold Phase2.renameSheet at h; recorded h
    all_goals (generalize Phase2.validateBook _ = checked at h; cases checked <;> simp at h; cases h; exact updateBook_undo _ _ _)
  · intro m after h; unfold Phase2.deleteSheet at h; recorded h
  · intro m after o h; unfold Features.addObject at h; recorded h
  · intro m after i h; unfold Features.removeObject at h; recorded h
  · intro m after n r g v a h; unfold Features.createPivot at h; recorded h
  · intro m after h; unfold Features.refreshPivot at h; recorded h
  · intro m after t h; unfold Features.importFunctions at h; recorded h

theorem cell_edit_leaves_rest_of_workbook : LeanCalcSpec.cell_edit_leaves_rest_of_workbook := by
  unfold LeanCalcSpec.cell_edit_leaves_rest_of_workbook
  intro m i v
  unfold Phase2.editCell
  split
  · simp
  · unfold Phase2.updateBook
    split
    · simp
    · refine ⟨by simp, rfl, ?_, ?_⟩
      · intro j other
        simp [Array.getElem?_setIfInBounds, Ne.symm other]
      · intro j
        by_cases hj : m.active = j
        · subst hj
          by_cases hin : m.active < m.book.size
          · simp [Array.getElem?_setIfInBounds, hin]
          · simp [Array.getElem?_setIfInBounds, hin]
        · simp [Array.getElem?_setIfInBounds, hj]

theorem formatting_keeps_contents : LeanCalcSpec.formatting_keeps_contents := by
  unfold LeanCalcSpec.formatting_keeps_contents
  refine ⟨?_, ?_⟩
  · intro m r format j
    obtain ⟨styles, shape⟩ : ∃ styles, Presentation.formatCells m r format =
        Phase2.updateBook m (m.book.set! m.active {m.book[m.active]! with styles := styles}) m.active :=
      ⟨_, rfl⟩
    rw [shape]
    unfold Phase2.updateBook
    split
    · simp
    · refine ⟨rfl, ?_⟩
      by_cases hj : m.active = j
      · subst hj
        by_cases hin : m.active < m.book.size
        · simp [Array.set!, Array.getElem?_setIfInBounds, hin]
        · simp [Array.set!, Array.getElem?_setIfInBounds, hin]
      · simp [Array.set!, Array.getElem?_setIfInBounds, hj]
  · intro m column width alignment j
    unfold Presentation.columnStyle Phase2.updateBook
    dsimp only
    split
    · simp
    · refine ⟨rfl, ?_⟩
      by_cases hj : m.active = j
      · subst hj
        by_cases hin : m.active < m.book.size
        · simp [Array.set!, Array.getElem?_setIfInBounds, hin]
        · simp [Array.set!, Array.getElem?_setIfInBounds, hin]
      · simp [Array.set!, Array.getElem?_setIfInBounds, hj]

theorem new_session_starts_empty : LeanCalcSpec.new_session_starts_empty := by
  unfold LeanCalcSpec.new_session_starts_empty
  refine ⟨by decide, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · intro i; simp [Phase2.Model.sheet, Sheet.get]
  · intro s first
    have : s = ({} : Phase2.NamedSheet) := by
      have h : (#[({} : Phase2.NamedSheet)] : Array Phase2.NamedSheet)[0]? = some s := first
      simpa using h.symm
    subst this
    exact ⟨rfl, rfl, rfl⟩

theorem cancelled_open_does_nothing : LeanCalcSpec.cancelled_open_does_nothing := by
  unfold LeanCalcSpec.cancelled_open_does_nothing
  intro state asked
  simp [step, asked, advance, applyCommand, tk, Engine.ask, Answer.asText, bind, StateT.bind,
    StateT.run, Except.bind, pure, StateT.pure, Except.pure]

theorem lcalc_file_holds_only_the_workbook : LeanCalcSpec.lcalc_file_holds_only_the_workbook := by
  unfold LeanCalcSpec.lcalc_file_holds_only_the_workbook
  intro first second firstPath secondPath d₁ d₂ c₁ c₂ firstNative secondNative sameWorkbook
  rw [native_bytes_use_checked_serializer first d₁ c₁ firstPath firstNative,
      native_bytes_use_checked_serializer second d₂ c₂ secondPath secondNative]
  have hb : first.book = second.book := congrArg Phase2.Snapshot.book sameWorkbook
  have ha : first.active = second.active := congrArg Phase2.Snapshot.active sameWorkbook
  rw [hb, ha]


/-! ## Which effects a command can request

`Quiet banned x` says that the engine computation `x` never requests an effect in
`banned`, whatever answers it is given. The lemmas below establish it for the engine's
building blocks; the generated lemmas then walk through every engine function. -/

private def Quiet (banned : Effect → Prop) {α : Type} (x : Engine α) : Prop :=
  ∀ turn : Turn, (∀ e ∈ turn.told, ¬ banned e) →
    match x turn with
    | .ok (_, after) => ∀ e ∈ after.told, ¬ banned e
    | .error (.need told question) => (∀ e ∈ told, ¬ banned e) ∧ ¬ banned question
    | .error (.error _) => True

private def Writes : Effect → Prop
  | .writeFile _ _ => True
  | _ => False

namespace Quiet
variable {banned : Effect → Prop} {α β : Type}

private theorem pure (a : α) : Quiet banned (Pure.pure a : Engine α) := fun _ h => h

private theorem bind {x : Engine α} {f : α → Engine β} (hx : Quiet banned x) (hf : ∀ a, Quiet banned (f a)) :
    Quiet banned (x >>= f) := by
  intro turn h
  have h1 := hx turn h
  have key : (x >>= f) turn = (x turn >>= fun p => f p.1 p.2) := rfl
  rw [key]
  cases hxt : x turn with
  | error e => rw [hxt] at h1; cases e <;> exact h1
  | ok r => rw [hxt] at h1; exact hf r.1 r.2 h1

private theorem fail (message : String) : Quiet banned (Engine.fail message : Engine α) := fun _ _ => trivial

private theorem tell {e : Effect} (ok : ¬ banned e) : Quiet banned (Engine.tell e) := by
  intro turn h
  have key : Engine.tell e turn = .ok ((), if turn.used < turn.answers.size then turn else {turn with told := turn.told.push e}) := rfl
  rw [key]
  show ∀ e' ∈ (if turn.used < turn.answers.size then turn else {turn with told := turn.told.push e}).told, ¬ banned e'
  split
  · exact h
  · intro e' he'
    simp at he'
    rcases he' with he' | rfl
    · exact h _ he'
    · exact ok

private theorem ask {e : Effect} (ok : ¬ banned e) : Quiet banned (Engine.ask e) := by
  intro turn h
  unfold Engine.ask
  cases turn.answers[turn.used]? with
  | none => exact ⟨h, ok⟩
  | some a => simp

private theorem get (field : Field α) : Quiet banned field.get := fun _ h => h
private theorem set (field : Field α) (v : α) : Quiet banned (field.set v) := fun _ h => h
private theorem modify (field : Field α) (f : α → α) : Quiet banned (field.modify f) := fun _ h => h
private theorem unwrap (v : Except String α) : Quiet banned (_root_.unwrap v) := by
  cases v with
  | ok a => exact pure a
  | error e => exact fail e
private theorem asText (a : Answer) : Quiet banned a.asText := by
  cases a <;> first | exact pure _ | exact fail _

private theorem forInList {σ γ : Type} (l : List γ) (init : σ) (f : γ → σ → Engine (ForInStep σ))
    (hf : ∀ a s, Quiet banned (f a s)) : Quiet banned (forIn l init f) := by
  induction l generalizing init with
  | nil => exact pure init
  | cons a l ih =>
    rw [List.forIn_cons]
    refine bind (hf a init) ?_
    intro r
    cases r with
    | done b => exact pure b
    | yield b => exact ih b
private theorem forInRange {σ : Type} (r : Std.Legacy.Range) (init : σ) (f : Nat → σ → Engine (ForInStep σ))
    (hf : ∀ a s, Quiet banned (f a s)) : Quiet banned (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact forInList _ _ _ hf
private theorem forInArray {σ γ : Type} (xs : Array γ) (init : σ) (f : γ → σ → Engine (ForInStep σ))
    (hf : ∀ a s, Quiet banned (f a s)) : Quiet banned (forIn xs init f) := by
  rw [← Array.forIn_toList]; exact forInList _ _ _ hf
private theorem discard {x : Engine α} (h : Quiet banned x) : Quiet banned (discard x) :=
  bind h (fun _ => pure _)
private theorem map {x : Engine α} (g : α → β) (h : Quiet banned x) : Quiet banned (g <$> x) := by
  have : g <$> x = x >>= fun a => Pure.pure (g a) := rfl
  rw [this]; exact bind h (fun _ => pure _)
private theorem tryCatch {x : Engine α} {handler : String → Engine α} (hx : Quiet banned x)
    (hh : ∀ m, Quiet banned (handler m)) : Quiet banned (MonadExcept.tryCatch x handler) := by
  intro turn h
  have key : (MonadExcept.tryCatch x handler) turn =
      (match x turn with | .error (.error message) => handler message turn | other => other) := rfl
  rw [key]
  have h1 := hx turn h
  cases hxt : x turn with
  | ok r => rw [hxt] at h1; exact h1
  | error e =>
    cases e with
    | error m => exact hh m turn h
    | need told q => rw [hxt] at h1; exact h1
end Quiet

syntax "quiet_known" : tactic
macro_rules | `(tactic| quiet_known) => `(tactic| assumption)
macro "quiet_step" : tactic => `(tactic| first
  | with_reducible intro _
  | with_reducible exact Quiet.pure _
  | with_reducible exact Quiet.fail _
  | with_reducible exact Quiet.get _
  | with_reducible exact Quiet.set _ _
  | with_reducible exact Quiet.modify _ _
  | with_reducible exact Quiet.unwrap _
  | with_reducible exact Quiet.asText _
  | ((with_reducible apply Quiet.tell); intro h; exact h)
  | ((with_reducible apply Quiet.ask); intro h; exact h)
  | with_reducible quiet_known
  | with_reducible apply Quiet.discard
  | with_reducible apply Quiet.map
  | with_reducible apply Quiet.bind
  | with_reducible apply Quiet.forInList
  | with_reducible apply Quiet.forInRange
  | with_reducible apply Quiet.forInArray
  | with_reducible apply Quiet.tryCatch
  | with_reducible split
  | with_reducible (dsimp only))
macro "quiet" : tactic => `(tactic| repeat quiet_step)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_tk (args : Array String) : Quiet Writes (tk args) := by
  unfold tk; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_tk _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_cmd (args : Array String) : Quiet Writes (cmd args) := by
  unfold cmd; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_cmd _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_script (s : String) : Quiet Writes (script s) := by
  unfold script; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_script _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_cmdIfDefined (args : Array String) : Quiet Writes (cmdIfDefined args) := by
  unfold cmdIfDefined; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_cmdIfDefined _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_realPath (path : String) : Quiet Writes (realPath path) := by
  unfold realPath; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_realPath _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_fileKind (path : String) : Quiet Writes (fileKind path) := by
  unfold fileKind; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_fileKind _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_fileSize (path : String) : Quiet Writes (fileSize path) := by
  unfold fileSize; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_fileSize _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_readOptional (path : String) : Quiet Writes (readOptional path) := by
  unfold readOptional; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_readOptional _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_readBinFile (path : String) : Quiet Writes (readBinFile path) := by
  unfold readBinFile; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_readBinFile _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_FileFormats_read (path : String) (bytes : ByteArray) : Quiet Writes (FileFormats.read path bytes) := by
  unfold FileFormats.read; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_FileFormats_read _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_FileFormats_isOurs (path : String) : Quiet Writes (FileFormats.isOurs path) := by
  unfold FileFormats.isOurs; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_FileFormats_isOurs _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_FileFormats_bytes (m : Phase2.Model) (path : String) (delimiter : Char) (created : Bool) : Quiet Writes (FileFormats.bytes m path delimiter created) := by
  unfold FileFormats.bytes; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_FileFormats_bytes _ _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_FileFormats_pdf (m : Phase2.Model) : Quiet Writes (FileFormats.pdf m) := by
  unfold FileFormats.pdf; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_FileFormats_pdf _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_currentRect  : Quiet Writes (currentRect ) := by
  unfold currentRect; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_currentRect)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_paintSelection  : Quiet Writes (paintSelection ) := by
  unfold paintSelection; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_paintSelection)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_paintFormulaRange (cells : List Nat) : Quiet Writes (paintFormulaRange cells) := by
  unfold paintFormulaRange; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_paintFormulaRange _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_clearFormulaPick  : Quiet Writes (clearFormulaPick ) := by
  unfold clearFormulaPick; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_clearFormulaPick)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_updateFormulaPick (p : FormulaPick) : Quiet Writes (updateFormulaPick p) := by
  unfold updateFormulaPick; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_updateFormulaPick _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_startFormulaPick (row col : Nat) (widget : String) (caret : Nat) (selection : Option (Nat × Nat)) : Quiet Writes (startFormulaPick row col widget caret selection) := by
  unfold startFormulaPick; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_startFormulaPick _ _ _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_extendFormulaPick (row col : Nat) : Quiet Writes (extendFormulaPick row col) := by
  unfold extendFormulaPick; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_extendFormulaPick _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_finishFormulaPick  : Quiet Writes (finishFormulaPick ) := by
  unfold finishFormulaPick; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_finishFormulaPick)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_refreshValues  : Quiet Writes (refreshValues ) := by
  unfold refreshValues; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_refreshValues)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_refreshStyles  : Quiet Writes (refreshStyles ) := by
  unfold refreshStyles; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_refreshStyles)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_promptArg (supplied : Option String) (title : String) (initial : String) : Quiet Writes (promptArg supplied title initial) := by
  unfold promptArg; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_promptArg _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_refreshConditions  : Quiet Writes (refreshConditions ) := by
  unfold refreshConditions; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_refreshConditions)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_showObjects  : Quiet Writes (showObjects ) := by
  unfold showObjects; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_showObjects)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_refreshFilter  : Quiet Writes (refreshFilter ) := by
  unfold refreshFilter; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_refreshFilter)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_refresh  : Quiet Writes (refresh ) := by
  unfold refresh; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_refresh)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_beginCellEdit (replacement : Option String) : Quiet Writes (beginCellEdit replacement) := by
  unfold beginCellEdit; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_beginCellEdit _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_setupGridStyle  : Quiet Writes (setupGridStyle ) := by
  unfold setupGridStyle; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_setupGridStyle)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_restoreWindowSize  : Quiet Writes (restoreWindowSize ) := by
  unfold restoreWindowSize; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_restoreWindowSize)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_rememberWindowSize  : Quiet Writes (rememberWindowSize ) := by
  unfold rememberWindowSize; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_rememberWindowSize)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_returnHome  : Quiet Writes (returnHome ) := by
  unfold returnHome; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_returnHome)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_commit  : Quiet Writes (commit ) := by
  unfold commit; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_commit)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_chooseSavePath (old : String) : Quiet Writes (chooseSavePath old) := by
  unfold chooseSavePath; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_chooseSavePath _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_readDocument (path : String) : Quiet Writes (readDocument path) := by
  unfold readDocument; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_readDocument _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_installDocument (d : OpenedDocument) : Quiet Writes (installDocument d) := by
  unfold installDocument; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_installDocument _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_loadFile (path : String) : Quiet Writes (loadFile path) := by
  unfold loadFile; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_loadFile _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_readText (path : String) : Quiet Writes (readText path) := by
  unfold readText; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_readText _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_selectWhole (kind : String) : Quiet Writes (selectWhole kind) := by
  unfold selectWhole; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_selectWhole _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_goToSheet (index : Nat) : Quiet Writes (goToSheet index) := by
  unfold goToSheet; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_goToSheet _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_switchSheet (next : Bool) : Quiet Writes (switchSheet next) := by
  unfold switchSheet; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_switchSheet _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_columnWidth (auto : Bool) (column : Option Nat) (requested : Nat) : Quiet Writes (columnWidth auto column requested) := by
  unfold columnWidth; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_columnWidth _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_alignOrWidth (kind requested : String) : Quiet Writes (alignOrWidth kind requested) := by
  unfold alignOrWidth; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_alignOrWidth _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_findCommand (kind : String) (supplied : Option String) : Quiet Writes (findCommand kind supplied) := by
  unfold findCommand; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_findCommand _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_sheetName (rename : Bool) (supplied : Option String) : Quiet Writes (sheetName rename supplied) := by
  unfold sheetName; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_sheetName _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem q_copyOrCut (cut : Bool) : Quiet Writes (copyOrCut cut) := by
  unfold copyOrCut; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact q_copyOrCut _)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
private theorem q_applyCommand (c : _root_.Command) (h : ¬ LeanCalcSpec.MayWriteFile c) :
    Quiet Writes (applyCommand c) := by
  cases c <;>
    first
    | (exfalso; exact h trivial)
    | (simp only [applyCommand]; quiet; done)
    | (unfold applyCommand; quiet; done)

/-- What `Quiet` means for the actions a step returns. -/
private theorem advance_quiet {banned : Effect → Prop} (window : ∀ args, ¬ banned (.window args))
    (state : State) (command : _root_.Command) (answers : Array Answer)
    (quiet : Quiet banned (applyCommand command)) (effect : Effect)
    (requested : Action.tell effect ∈ (advance state command answers).2 ∨
      Action.ask effect ∈ (advance state command answers).2) : ¬ banned effect := by
  have quiet := quiet {state := {state with pending := none}, answers := answers} (by simp)
  unfold advance at requested
  have same : (applyCommand command).run {state := {state with pending := none}, answers := answers} =
      applyCommand command {state := {state with pending := none}, answers := answers} := rfl
  rw [same] at requested
  cases run : applyCommand command {state := {state with pending := none}, answers := answers} with
  | ok r =>
    rw [run] at quiet requested
    obtain ⟨value, turn⟩ := r
    simp only [Array.mem_map] at requested
    rcases requested with ⟨e, he, eq⟩ | ⟨e, he, eq⟩
    · cases eq; exact quiet _ he
    · cases eq
  | error halt =>
    rw [run] at quiet requested
    cases halt with
    | error message =>
      simp [reportError] at requested
      subst requested; exact window _
    | need told question =>
      simp only [Array.mem_push, Array.mem_map] at requested
      rcases requested with (⟨e, he, eq⟩ | eq) | (⟨e, he, eq⟩ | eq)
      · cases eq; exact quiet.1 _ he
      · cases eq
      · cases eq
      · cases eq; exact quiet.2

theorem only_save_and_export_write_files : LeanCalcSpec.only_save_and_export_write_files := by
  unfold LeanCalcSpec.only_save_and_export_write_files
  intro state command answers path contents requested
  apply Classical.byContradiction
  intro notAllowed
  exact advance_quiet (banned := Writes) (fun _ h => h) state command answers
    (q_applyCommand command notAllowed) _ requested trivial

private def Reads : Effect → Prop
  | .readFile _ => True
  | _ => False
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_tk (args : Array String) : Quiet Reads (tk args) := by
  unfold tk; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_tk _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_cmd (args : Array String) : Quiet Reads (cmd args) := by
  unfold cmd; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_cmd _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_script (s : String) : Quiet Reads (script s) := by
  unfold script; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_script _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_cmdIfDefined (args : Array String) : Quiet Reads (cmdIfDefined args) := by
  unfold cmdIfDefined; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_cmdIfDefined _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_realPath (path : String) : Quiet Reads (realPath path) := by
  unfold realPath; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_realPath _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_fileKind (path : String) : Quiet Reads (fileKind path) := by
  unfold fileKind; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_fileKind _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_fileSize (path : String) : Quiet Reads (fileSize path) := by
  unfold fileSize; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_fileSize _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_atomicWrite (path : String) (bytes : ByteArray) : Quiet Reads (atomicWrite path bytes) := by
  unfold atomicWrite; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_atomicWrite _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_FileFormats_read (path : String) (bytes : ByteArray) : Quiet Reads (FileFormats.read path bytes) := by
  unfold FileFormats.read; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_FileFormats_read _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_FileFormats_isOurs (path : String) : Quiet Reads (FileFormats.isOurs path) := by
  unfold FileFormats.isOurs; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_FileFormats_isOurs _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_FileFormats_bytes (m : Phase2.Model) (path : String) (delimiter : Char) (created : Bool) : Quiet Reads (FileFormats.bytes m path delimiter created) := by
  unfold FileFormats.bytes; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_FileFormats_bytes _ _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_FileFormats_pdf (m : Phase2.Model) : Quiet Reads (FileFormats.pdf m) := by
  unfold FileFormats.pdf; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_FileFormats_pdf _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_currentRect  : Quiet Reads (currentRect ) := by
  unfold currentRect; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_currentRect)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_paintSelection  : Quiet Reads (paintSelection ) := by
  unfold paintSelection; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_paintSelection)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_paintFormulaRange (cells : List Nat) : Quiet Reads (paintFormulaRange cells) := by
  unfold paintFormulaRange; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_paintFormulaRange _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_clearFormulaPick  : Quiet Reads (clearFormulaPick ) := by
  unfold clearFormulaPick; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_clearFormulaPick)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_updateFormulaPick (p : FormulaPick) : Quiet Reads (updateFormulaPick p) := by
  unfold updateFormulaPick; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_updateFormulaPick _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_startFormulaPick (row col : Nat) (widget : String) (caret : Nat) (selection : Option (Nat × Nat)) : Quiet Reads (startFormulaPick row col widget caret selection) := by
  unfold startFormulaPick; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_startFormulaPick _ _ _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_extendFormulaPick (row col : Nat) : Quiet Reads (extendFormulaPick row col) := by
  unfold extendFormulaPick; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_extendFormulaPick _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_finishFormulaPick  : Quiet Reads (finishFormulaPick ) := by
  unfold finishFormulaPick; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_finishFormulaPick)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_refreshValues  : Quiet Reads (refreshValues ) := by
  unfold refreshValues; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_refreshValues)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_refreshStyles  : Quiet Reads (refreshStyles ) := by
  unfold refreshStyles; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_refreshStyles)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_promptArg (supplied : Option String) (title : String) (initial : String) : Quiet Reads (promptArg supplied title initial) := by
  unfold promptArg; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_promptArg _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_refreshConditions  : Quiet Reads (refreshConditions ) := by
  unfold refreshConditions; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_refreshConditions)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_showObjects  : Quiet Reads (showObjects ) := by
  unfold showObjects; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_showObjects)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_refreshFilter  : Quiet Reads (refreshFilter ) := by
  unfold refreshFilter; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_refreshFilter)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_refresh  : Quiet Reads (refresh ) := by
  unfold refresh; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_refresh)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_beginCellEdit (replacement : Option String) : Quiet Reads (beginCellEdit replacement) := by
  unfold beginCellEdit; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_beginCellEdit _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_setupGridStyle  : Quiet Reads (setupGridStyle ) := by
  unfold setupGridStyle; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_setupGridStyle)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_restoreWindowSize  : Quiet Reads (restoreWindowSize ) := by
  unfold restoreWindowSize; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_restoreWindowSize)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_rememberWindowSize  : Quiet Reads (rememberWindowSize ) := by
  unfold rememberWindowSize; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_rememberWindowSize)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_returnHome  : Quiet Reads (returnHome ) := by
  unfold returnHome; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_returnHome)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_commit  : Quiet Reads (commit ) := by
  unfold commit; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_commit)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_chooseSavePath (old : String) : Quiet Reads (chooseSavePath old) := by
  unfold chooseSavePath; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_chooseSavePath _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_finishSave (path : String) (expected observed : Option ByteArray) (bytes : ByteArray) : Quiet Reads (finishSave path expected observed bytes) := by
  unfold finishSave; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_finishSave _ _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_installDocument (d : OpenedDocument) : Quiet Reads (installDocument d) := by
  unfold installDocument; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_installDocument _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_selectWhole (kind : String) : Quiet Reads (selectWhole kind) := by
  unfold selectWhole; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_selectWhole _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_goToSheet (index : Nat) : Quiet Reads (goToSheet index) := by
  unfold goToSheet; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_goToSheet _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_switchSheet (next : Bool) : Quiet Reads (switchSheet next) := by
  unfold switchSheet; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_switchSheet _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_columnWidth (auto : Bool) (column : Option Nat) (requested : Nat) : Quiet Reads (columnWidth auto column requested) := by
  unfold columnWidth; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_columnWidth _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_alignOrWidth (kind requested : String) : Quiet Reads (alignOrWidth kind requested) := by
  unfold alignOrWidth; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_alignOrWidth _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_findCommand (kind : String) (supplied : Option String) : Quiet Reads (findCommand kind supplied) := by
  unfold findCommand; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_findCommand _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_sheetName (rename : Bool) (supplied : Option String) : Quiet Reads (sheetName rename supplied) := by
  unfold sheetName; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_sheetName _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem r_copyOrCut (cut : Bool) : Quiet Reads (copyOrCut cut) := by
  unfold copyOrCut; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact r_copyOrCut _)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
private theorem r_applyCommand (c : _root_.Command) (h : ¬ LeanCalcSpec.MayReadFile c) :
    Quiet Reads (applyCommand c) := by
  cases c <;>
    first
    | (exfalso; exact h trivial)
    | (simp only [applyCommand]; quiet; done)
    | (unfold applyCommand; quiet; done)

theorem only_open_import_and_save_read_files : LeanCalcSpec.only_open_import_and_save_read_files := by
  unfold LeanCalcSpec.only_open_import_and_save_read_files
  intro state command answers path requested
  apply Classical.byContradiction
  intro notAllowed
  exact advance_quiet (banned := Reads) (fun _ h => h) state command answers
    (r_applyCommand command notAllowed) _ requested trivial

private def Converts : Effect → Prop
  | .decodeForeign _ _ => True
  | .encodeForeign _ _ _ _ => True
  | _ => False
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_tk (args : Array String) : Quiet Converts (tk args) := by
  unfold tk; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_tk _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_cmd (args : Array String) : Quiet Converts (cmd args) := by
  unfold cmd; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_cmd _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_script (s : String) : Quiet Converts (script s) := by
  unfold script; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_script _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_cmdIfDefined (args : Array String) : Quiet Converts (cmdIfDefined args) := by
  unfold cmdIfDefined; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_cmdIfDefined _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_realPath (path : String) : Quiet Converts (realPath path) := by
  unfold realPath; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_realPath _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_fileKind (path : String) : Quiet Converts (fileKind path) := by
  unfold fileKind; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_fileKind _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_fileSize (path : String) : Quiet Converts (fileSize path) := by
  unfold fileSize; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_fileSize _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_readOptional (path : String) : Quiet Converts (readOptional path) := by
  unfold readOptional; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_readOptional _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_readBinFile (path : String) : Quiet Converts (readBinFile path) := by
  unfold readBinFile; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_readBinFile _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_atomicWrite (path : String) (bytes : ByteArray) : Quiet Converts (atomicWrite path bytes) := by
  unfold atomicWrite; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_atomicWrite _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_FileFormats_isOurs (path : String) : Quiet Converts (FileFormats.isOurs path) := by
  unfold FileFormats.isOurs; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_FileFormats_isOurs _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_FileFormats_pdf (m : Phase2.Model) : Quiet Converts (FileFormats.pdf m) := by
  unfold FileFormats.pdf; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_FileFormats_pdf _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_currentRect  : Quiet Converts (currentRect ) := by
  unfold currentRect; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_currentRect)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_paintSelection  : Quiet Converts (paintSelection ) := by
  unfold paintSelection; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_paintSelection)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_paintFormulaRange (cells : List Nat) : Quiet Converts (paintFormulaRange cells) := by
  unfold paintFormulaRange; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_paintFormulaRange _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_clearFormulaPick  : Quiet Converts (clearFormulaPick ) := by
  unfold clearFormulaPick; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_clearFormulaPick)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_updateFormulaPick (p : FormulaPick) : Quiet Converts (updateFormulaPick p) := by
  unfold updateFormulaPick; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_updateFormulaPick _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_startFormulaPick (row col : Nat) (widget : String) (caret : Nat) (selection : Option (Nat × Nat)) : Quiet Converts (startFormulaPick row col widget caret selection) := by
  unfold startFormulaPick; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_startFormulaPick _ _ _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_extendFormulaPick (row col : Nat) : Quiet Converts (extendFormulaPick row col) := by
  unfold extendFormulaPick; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_extendFormulaPick _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_finishFormulaPick  : Quiet Converts (finishFormulaPick ) := by
  unfold finishFormulaPick; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_finishFormulaPick)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_refreshValues  : Quiet Converts (refreshValues ) := by
  unfold refreshValues; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_refreshValues)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_refreshStyles  : Quiet Converts (refreshStyles ) := by
  unfold refreshStyles; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_refreshStyles)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_promptArg (supplied : Option String) (title : String) (initial : String) : Quiet Converts (promptArg supplied title initial) := by
  unfold promptArg; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_promptArg _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_refreshConditions  : Quiet Converts (refreshConditions ) := by
  unfold refreshConditions; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_refreshConditions)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_showObjects  : Quiet Converts (showObjects ) := by
  unfold showObjects; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_showObjects)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_refreshFilter  : Quiet Converts (refreshFilter ) := by
  unfold refreshFilter; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_refreshFilter)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_refresh  : Quiet Converts (refresh ) := by
  unfold refresh; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_refresh)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_beginCellEdit (replacement : Option String) : Quiet Converts (beginCellEdit replacement) := by
  unfold beginCellEdit; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_beginCellEdit _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_setupGridStyle  : Quiet Converts (setupGridStyle ) := by
  unfold setupGridStyle; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_setupGridStyle)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_saveChecked (path : String) (expected : Option ByteArray) (sheet : Sheet) : Quiet Converts (saveChecked path expected sheet) := by
  unfold saveChecked; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_saveChecked _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_restoreWindowSize  : Quiet Converts (restoreWindowSize ) := by
  unfold restoreWindowSize; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_restoreWindowSize)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_rememberWindowSize  : Quiet Converts (rememberWindowSize ) := by
  unfold rememberWindowSize; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_rememberWindowSize)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_returnHome  : Quiet Converts (returnHome ) := by
  unfold returnHome; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_returnHome)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_commit  : Quiet Converts (commit ) := by
  unfold commit; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_commit)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_chooseSavePath (old : String) : Quiet Converts (chooseSavePath old) := by
  unfold chooseSavePath; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_chooseSavePath _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_finishSave (path : String) (expected observed : Option ByteArray) (bytes : ByteArray) : Quiet Converts (finishSave path expected observed bytes) := by
  unfold finishSave; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_finishSave _ _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_installDocument (d : OpenedDocument) : Quiet Converts (installDocument d) := by
  unfold installDocument; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_installDocument _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_readText (path : String) : Quiet Converts (readText path) := by
  unfold readText; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_readText _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_selectWhole (kind : String) : Quiet Converts (selectWhole kind) := by
  unfold selectWhole; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_selectWhole _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_goToSheet (index : Nat) : Quiet Converts (goToSheet index) := by
  unfold goToSheet; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_goToSheet _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_switchSheet (next : Bool) : Quiet Converts (switchSheet next) := by
  unfold switchSheet; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_switchSheet _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_columnWidth (auto : Bool) (column : Option Nat) (requested : Nat) : Quiet Converts (columnWidth auto column requested) := by
  unfold columnWidth; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_columnWidth _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_alignOrWidth (kind requested : String) : Quiet Converts (alignOrWidth kind requested) := by
  unfold alignOrWidth; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_alignOrWidth _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_findCommand (kind : String) (supplied : Option String) : Quiet Converts (findCommand kind supplied) := by
  unfold findCommand; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_findCommand _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_sheetName (rename : Bool) (supplied : Option String) : Quiet Converts (sheetName rename supplied) := by
  unfold sheetName; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_sheetName _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem c_copyOrCut (cut : Bool) : Quiet Converts (copyOrCut cut) := by
  unfold copyOrCut; quiet
macro_rules | `(tactic| quiet_known) => `(tactic| exact c_copyOrCut _)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
private theorem c_applyCommand (c : _root_.Command) (h : ¬ LeanCalcSpec.MayUseConverter c) :
    Quiet Converts (applyCommand c) := by
  cases c <;>
    first
    | (exfalso; exact h trivial)
    | (simp only [applyCommand]; quiet; done)
    | (unfold applyCommand; quiet; done)

theorem converters_run_only_when_opening_or_saving : LeanCalcSpec.converters_run_only_when_opening_or_saving := by
  unfold LeanCalcSpec.converters_run_only_when_opening_or_saving
  intro state command answers effect requested converts
  apply Classical.byContradiction
  intro notAllowed
  have quiet := advance_quiet (banned := Converts) (fun _ h => h) state command answers
    (c_applyCommand command notAllowed) effect requested
  rcases converts with ⟨extension, contents, rfl⟩ | ⟨extension, book, active, created, rfl⟩
  · exact quiet trivial
  · exact quiet trivial

/-! ## Desired specs, third batch -/

theorem overlong_entry_is_refused_not_cut : LeanCalcSpec.overlong_entry_is_refused_not_cut := by
  unfold LeanCalcSpec.overlong_entry_is_refused_not_cut
  constructor
  · intro turn typed next tooLong
    cases home : turn.state.selection.editHome <;>
      simp [commit, returnHome, editHome, selectionAnchor, Field.modify, tk, Engine.ask, Answer.asText, bind, StateT.bind, Except.bind, next, tooLong,
        Engine.fail, pure, StateT.pure, Except.pure, Field.get, Field.set, selected, model, home]
  · intro model destination table origin tooLong
    unfold Phase2.pasteTable
    simp only [bind, Except.bind, pure, Except.pure]
    split
    · exact ⟨_, rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · rename_i h1 h2
        exfalso; apply h2
        rw [Array.any_eq_true] at tooLong ⊢
        obtain ⟨i, hi, bad⟩ := tooLong
        refine ⟨i, hi, ?_⟩
        rw [Array.any_eq_true] at bad
        obtain ⟨j, hj, long⟩ := bad
        have notAll : (table[i].all Phase2.validCell) = false := by
          rw [Bool.eq_false_iff]
          intro all
          rw [Array.all_eq_true] at all
          have ok := all j hj
          simp [Phase2.validCell] at ok long
          omega
        simp [notAll]

private theorem updateBook_valid (m : Phase2.Model) (b : Phase2.Book) (a : Nat) (hb : Phase2.validateBook b = .ok ()) : LeanCalcSpec.StaysValid m (Phase2.updateBook m b a) := by
  unfold Phase2.updateBook
  split
  · exact Or.inl rfl
  · exact Or.inr hb

local macro "validated" h:ident : tactic => `(tactic| (
  simp only [bind, Except.bind, pure, Except.pure] at $h:ident
  repeat (split at $h:ident <;> try (simp [throw, throwThe, MonadExceptOf.throw] at $h:ident))
  all_goals (try (cases $h:ident; exact updateBook_valid _ _ _ (by assumption)))))

private theorem t_rename (m m' : Phase2.Model) (name : String) (h : Phase2.renameSheet m name = .ok m') : LeanCalcSpec.StaysValid m m' := by
  unfold Phase2.renameSheet at h; validated h
  all_goals (generalize hv : Phase2.validateBook _ = checked at h; cases checked <;> simp at h; cases h; exact updateBook_valid _ _ _ hv)
private theorem t_deleteSheet (m m' : Phase2.Model) (h : Phase2.deleteSheet m = .ok m') : LeanCalcSpec.StaysValid m m' := by
  unfold Phase2.deleteSheet at h; validated h
private theorem t_sort (m m' : Phase2.Model) (r : Phase2.Rect) (c : Nat) (d : Bool) (h : Presentation.sortRows m r c d = .ok m') : LeanCalcSpec.StaysValid m m' := by
  unfold Presentation.sortRows at h; validated h
private theorem t_pasteTable (m m' : Phase2.Model) (d : Nat) (t : Phase2.Table) (o : Option (Nat × Nat)) (h : Phase2.pasteTable m d t o = .ok m') : LeanCalcSpec.StaysValid m m' := by
  unfold Phase2.pasteTable at h; validated h
private theorem t_pasteSel (m m' : Phase2.Model) (r : Phase2.Rect) (t : Phase2.Table) (o : Option (Nat × Nat)) (h : Phase2.pasteSelection m r t o = .ok m') : LeanCalcSpec.StaysValid m m' := by
  unfold Phase2.pasteSelection at h; validated h
  exact t_pasteTable _ _ _ _ _ h
private theorem t_move (m m' : Phase2.Model) (s : Nat) (r : Phase2.Rect) (d : Nat) (h : Phase2.moveRect m s r d = .ok m') : LeanCalcSpec.StaysValid m m' := by
  unfold Phase2.moveRect at h; validated h
private theorem t_csv (m m' : Phase2.Model) (t : String) (d : Char) (h : Phase2.importCSV m t d = .ok m') : LeanCalcSpec.StaysValid m m' := by
  unfold Phase2.importCSV at h; validated h
private theorem t_addObject (m m' : Phase2.Model) (o : Phase2.SheetObject) (h : Features.addObject m o = .ok m') : LeanCalcSpec.StaysValid m m' := by
  unfold Features.addObject at h; validated h
private theorem t_removeObject (m m' : Phase2.Model) (i : Nat) (h : Features.removeObject m i = .ok m') : LeanCalcSpec.StaysValid m m' := by
  unfold Features.removeObject at h; validated h
private theorem t_pivot (m m' : Phase2.Model) (n : String) (r : Phase2.Rect) (g v : Nat) (a : String) (h : Features.createPivot m n r g v a = .ok m') : LeanCalcSpec.StaysValid m m' := by
  unfold Features.createPivot at h; validated h
private theorem t_refreshPivot (m m' : Phase2.Model) (h : Features.refreshPivot m = .ok m') : LeanCalcSpec.StaysValid m m' := by
  unfold Features.refreshPivot at h; validated h
private theorem t_importFunctions (m m' : Phase2.Model) (t : String) (h : Features.importFunctions m t = .ok m') : LeanCalcSpec.StaysValid m m' := by
  unfold Features.importFunctions at h; validated h



theorem checked_changes_leave_a_valid_workbook : LeanCalcSpec.checked_changes_leave_a_valid_workbook := by
  unfold LeanCalcSpec.checked_changes_leave_a_valid_workbook
  exact ⟨t_pasteTable, t_pasteSel, t_move, t_csv, t_sort, t_rename, t_deleteSheet,
    t_addObject, t_removeObject, t_pivot, t_refreshPivot, t_importFunctions⟩

/-! ## Which part of the state a command can change -/

private def Keeps {β : Type} (proj : State → β) {α : Type} (x : Engine α) : Prop :=
  ∀ turn : Turn,
    match x turn with
    | .ok (_, after) => proj after.state = proj turn.state
    | .error _ => True

private def fileRecord (s : State) : FileRecord := s.file

namespace Keeps
variable {β : Type} {proj : State → β} {α γ : Type}

private theorem pure (a : α) : Keeps proj (Pure.pure a : Engine α) := fun _ => rfl

private theorem bind {x : Engine α} {f : α → Engine γ} (hx : Keeps proj x) (hf : ∀ a, Keeps proj (f a)) :
    Keeps proj (x >>= f) := by
  intro turn
  have h1 := hx turn
  have key : (x >>= f) turn = (x turn >>= fun p => f p.1 p.2) := rfl
  rw [key]
  cases hxt : x turn with
  | error e => trivial
  | ok r =>
    rw [hxt] at h1
    have h2 := hf r.1 r.2
    show match f r.1 r.2 with | .ok (_, after) => proj after.state = proj turn.state | .error _ => True
    cases hft : f r.1 r.2 with
    | error e => trivial
    | ok r2 => rw [hft] at h2; exact h2.trans h1

private theorem fail (message : String) : Keeps proj (Engine.fail message : Engine α) := fun _ => trivial

private theorem tell (e : Effect) : Keeps proj (Engine.tell e) := by
  intro turn
  have key : Engine.tell e turn = .ok ((), if turn.used < turn.answers.size then turn else {turn with told := turn.told.push e}) := rfl
  rw [key]
  show proj (if turn.used < turn.answers.size then turn else {turn with told := turn.told.push e}).state = proj turn.state
  split <;> rfl

private theorem ask (e : Effect) : Keeps proj (Engine.ask e) := by
  intro turn
  unfold Engine.ask
  cases turn.answers[turn.used]? with
  | none => trivial
  | some a => rfl

private theorem get (field : Field α) : Keeps proj field.get := fun _ => rfl
private theorem set (field : Field α) (v : α) (same : ∀ s, proj (field.write v s) = proj s) :
    Keeps proj (field.set v) := fun turn => same turn.state
private theorem modify (field : Field α) (f : α → α) (same : ∀ v s, proj (field.write v s) = proj s) :
    Keeps proj (field.modify f) := fun turn => same _ turn.state
private theorem unwrap (v : Except String α) : Keeps proj (_root_.unwrap v) := by
  cases v with
  | ok a => exact pure a
  | error e => exact fail e
private theorem asText (a : Answer) : Keeps proj a.asText := by
  cases a <;> first | exact pure _ | exact fail _

private theorem forInList {σ δ : Type} (l : List δ) (init : σ) (f : δ → σ → Engine (ForInStep σ))
    (hf : ∀ a s, Keeps proj (f a s)) : Keeps proj (forIn l init f) := by
  induction l generalizing init with
  | nil => exact pure init
  | cons a l ih =>
    rw [List.forIn_cons]
    refine bind (hf a init) ?_
    intro r
    cases r with
    | done b => exact pure b
    | yield b => exact ih b
private theorem forInRange {σ : Type} (r : Std.Legacy.Range) (init : σ) (f : Nat → σ → Engine (ForInStep σ))
    (hf : ∀ a s, Keeps proj (f a s)) : Keeps proj (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact forInList _ _ _ hf
private theorem forInArray {σ δ : Type} (xs : Array δ) (init : σ) (f : δ → σ → Engine (ForInStep σ))
    (hf : ∀ a s, Keeps proj (f a s)) : Keeps proj (forIn xs init f) := by
  rw [← Array.forIn_toList]; exact forInList _ _ _ hf
private theorem discard {x : Engine α} (h : Keeps proj x) : Keeps proj (discard x) :=
  bind h (fun _ => pure _)
private theorem map {x : Engine α} (g : α → γ) (h : Keeps proj x) : Keeps proj (g <$> x) := by
  have : g <$> x = x >>= fun a => Pure.pure (g a) := rfl
  rw [this]; exact bind h (fun _ => pure _)
private theorem tryCatch {x : Engine α} {handler : String → Engine α} (hx : Keeps proj x)
    (hh : ∀ m, Keeps proj (handler m)) : Keeps proj (MonadExcept.tryCatch x handler) := by
  intro turn
  have key : (MonadExcept.tryCatch x handler) turn =
      (match x turn with | .error (.error message) => handler message turn | other => other) := rfl
  rw [key]
  have h1 := hx turn
  cases hxt : x turn with
  | ok r => rw [hxt] at h1; exact h1
  | error e =>
    cases e with
    | error m => exact hh m turn
    | need told q => trivial
end Keeps

local syntax "keeps_known" : tactic
macro_rules | `(tactic| keeps_known) => `(tactic| assumption)
local macro "keeps_step" : tactic => `(tactic| first
  | with_reducible intro _
  | with_reducible exact Keeps.pure _
  | with_reducible exact Keeps.fail _
  | with_reducible exact Keeps.get _
  | ((with_reducible apply Keeps.set); intro _; rfl)
  | ((with_reducible apply Keeps.modify); intro _ _; rfl)
  | with_reducible exact Keeps.unwrap _
  | with_reducible exact Keeps.asText _
  | with_reducible exact Keeps.tell _
  | with_reducible exact Keeps.ask _
  | with_reducible keeps_known
  | with_reducible apply Keeps.discard
  | with_reducible apply Keeps.map
  | with_reducible apply Keeps.bind
  | with_reducible apply Keeps.forInList
  | with_reducible apply Keeps.forInRange
  | with_reducible apply Keeps.forInArray
  | with_reducible apply Keeps.tryCatch
  | with_reducible split
  | with_reducible (dsimp only))
local macro "keeps" : tactic => `(tactic| repeat keeps_step)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_tk (args : Array String) : Keeps fileRecord (tk args) := by
  unfold tk; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_tk _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_cmd (args : Array String) : Keeps fileRecord (cmd args) := by
  unfold cmd; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_cmd _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_script (s : String) : Keeps fileRecord (script s) := by
  unfold script; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_script _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_cmdIfDefined (args : Array String) : Keeps fileRecord (cmdIfDefined args) := by
  unfold cmdIfDefined; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_cmdIfDefined _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_realPath (path : String) : Keeps fileRecord (realPath path) := by
  unfold realPath; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_realPath _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_fileKind (path : String) : Keeps fileRecord (fileKind path) := by
  unfold fileKind; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_fileKind _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_fileSize (path : String) : Keeps fileRecord (fileSize path) := by
  unfold fileSize; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_fileSize _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_readOptional (path : String) : Keeps fileRecord (readOptional path) := by
  unfold readOptional; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_readOptional _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_readBinFile (path : String) : Keeps fileRecord (readBinFile path) := by
  unfold readBinFile; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_readBinFile _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_atomicWrite (path : String) (bytes : ByteArray) : Keeps fileRecord (atomicWrite path bytes) := by
  unfold atomicWrite; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_atomicWrite _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_FileFormats_read (path : String) (bytes : ByteArray) : Keeps fileRecord (FileFormats.read path bytes) := by
  unfold FileFormats.read; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_FileFormats_read _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_FileFormats_isOurs (path : String) : Keeps fileRecord (FileFormats.isOurs path) := by
  unfold FileFormats.isOurs; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_FileFormats_isOurs _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_FileFormats_bytes (m : Phase2.Model) (path : String) (delimiter : Char) (created : Bool) : Keeps fileRecord (FileFormats.bytes m path delimiter created) := by
  unfold FileFormats.bytes; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_FileFormats_bytes _ _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_FileFormats_pdf (m : Phase2.Model) : Keeps fileRecord (FileFormats.pdf m) := by
  unfold FileFormats.pdf; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_FileFormats_pdf _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_currentRect  : Keeps fileRecord (currentRect ) := by
  unfold currentRect; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_currentRect)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_paintSelection  : Keeps fileRecord (paintSelection ) := by
  unfold paintSelection; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_paintSelection)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_paintFormulaRange (cells : List Nat) : Keeps fileRecord (paintFormulaRange cells) := by
  unfold paintFormulaRange; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_paintFormulaRange _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_clearFormulaPick  : Keeps fileRecord (clearFormulaPick ) := by
  unfold clearFormulaPick; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_clearFormulaPick)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_updateFormulaPick (p : FormulaPick) : Keeps fileRecord (updateFormulaPick p) := by
  unfold updateFormulaPick; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_updateFormulaPick _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_startFormulaPick (row col : Nat) (widget : String) (caret : Nat) (selection : Option (Nat × Nat)) : Keeps fileRecord (startFormulaPick row col widget caret selection) := by
  unfold startFormulaPick; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_startFormulaPick _ _ _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_extendFormulaPick (row col : Nat) : Keeps fileRecord (extendFormulaPick row col) := by
  unfold extendFormulaPick; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_extendFormulaPick _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_finishFormulaPick  : Keeps fileRecord (finishFormulaPick ) := by
  unfold finishFormulaPick; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_finishFormulaPick)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_refreshValues  : Keeps fileRecord (refreshValues ) := by
  unfold refreshValues; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_refreshValues)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_refreshStyles  : Keeps fileRecord (refreshStyles ) := by
  unfold refreshStyles; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_refreshStyles)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_promptArg (supplied : Option String) (title : String) (initial : String) : Keeps fileRecord (promptArg supplied title initial) := by
  unfold promptArg; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_promptArg _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_refreshConditions  : Keeps fileRecord (refreshConditions ) := by
  unfold refreshConditions; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_refreshConditions)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_showObjects  : Keeps fileRecord (showObjects ) := by
  unfold showObjects; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_showObjects)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_refreshFilter  : Keeps fileRecord (refreshFilter ) := by
  unfold refreshFilter; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_refreshFilter)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_refresh  : Keeps fileRecord (refresh ) := by
  unfold refresh; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_refresh)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_beginCellEdit (replacement : Option String) : Keeps fileRecord (beginCellEdit replacement) := by
  unfold beginCellEdit; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_beginCellEdit _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_setupGridStyle  : Keeps fileRecord (setupGridStyle ) := by
  unfold setupGridStyle; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_setupGridStyle)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_saveChecked (path : String) (expected : Option ByteArray) (sheet : Sheet) : Keeps fileRecord (saveChecked path expected sheet) := by
  unfold saveChecked; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_saveChecked _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_restoreWindowSize  : Keeps fileRecord (restoreWindowSize ) := by
  unfold restoreWindowSize; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_restoreWindowSize)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_rememberWindowSize  : Keeps fileRecord (rememberWindowSize ) := by
  unfold rememberWindowSize; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_rememberWindowSize)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_returnHome  : Keeps fileRecord (returnHome ) := by
  unfold returnHome; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_returnHome)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_commit  : Keeps fileRecord (commit ) := by
  unfold commit; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_commit)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_chooseSavePath (old : String) : Keeps fileRecord (chooseSavePath old) := by
  unfold chooseSavePath; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_chooseSavePath _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_readDocument (path : String) : Keeps fileRecord (readDocument path) := by
  unfold readDocument; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_readDocument _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_readText (path : String) : Keeps fileRecord (readText path) := by
  unfold readText; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_readText _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_selectWhole (kind : String) : Keeps fileRecord (selectWhole kind) := by
  unfold selectWhole; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_selectWhole _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_goToSheet (index : Nat) : Keeps fileRecord (goToSheet index) := by
  unfold goToSheet; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_goToSheet _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_switchSheet (next : Bool) : Keeps fileRecord (switchSheet next) := by
  unfold switchSheet; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_switchSheet _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_columnWidth (auto : Bool) (column : Option Nat) (requested : Nat) : Keeps fileRecord (columnWidth auto column requested) := by
  unfold columnWidth; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_columnWidth _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_alignOrWidth (kind requested : String) : Keeps fileRecord (alignOrWidth kind requested) := by
  unfold alignOrWidth; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_alignOrWidth _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_findCommand (kind : String) (supplied : Option String) : Keeps fileRecord (findCommand kind supplied) := by
  unfold findCommand; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_findCommand _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_sheetName (rename : Bool) (supplied : Option String) : Keeps fileRecord (sheetName rename supplied) := by
  unfold sheetName; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_sheetName _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem f_copyOrCut (cut : Bool) : Keeps fileRecord (copyOrCut cut) := by
  unfold copyOrCut; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact f_copyOrCut _)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
private theorem f_applyCommand (c : _root_.Command) (h : ¬ LeanCalcSpec.MayChangeFileRecord c) :
    Keeps fileRecord (applyCommand c) := by
  cases c <;>
    first
    | (exfalso; exact h trivial)
    | (simp only [applyCommand]; keeps; done)
    | (unfold applyCommand; keeps; done)

theorem only_file_commands_change_the_file_record : LeanCalcSpec.only_file_commands_change_the_file_record := by
  unfold LeanCalcSpec.only_file_commands_change_the_file_record
  intro state command answers other
  have kept := f_applyCommand command other {state := {state with pending := none}, answers := answers}
  unfold advance
  have same : (applyCommand command).run {state := {state with pending := none}, answers := answers} =
      applyCommand command {state := {state with pending := none}, answers := answers} := rfl
  rw [same]
  cases run : applyCommand command {state := {state with pending := none}, answers := answers} with
  | ok r => rw [run] at kept; exact kept
  | error halt => cases halt <;> rfl

theorem reused_results_match_full_recalculation : LeanCalcSpec.reused_results_match_full_recalculation := by
  unfold LeanCalcSpec.reused_results_match_full_recalculation
  constructor
  · intro cache sheet cell inSheet fresh
    unfold Incremental.display LeanCalcSpec.fullRecalculation
    dsimp only
    split
    · exact ⟨rfl, rfl, fresh⟩
    · split
      · rename_i value found
        refine ⟨?_, rfl, fresh⟩
        apply fresh sheet cell value inSheet
        cases look : cache.values[sheet*maxCells+cell]? with
        | none => simp [look] at found
        | some inner => simp [look] at found; simp [found]
      · refine ⟨rfl, rfl, ?_⟩
        intro s c shown hc hit
        dsimp only at hit ⊢
        rw [Std.HashMap.getElem?_insert] at hit
        split at hit
        · rename_i same
          have key : sheet*maxCells+cell = s*maxCells+c := by simpa using same
          simp only [maxCells, maxRows] at key hc inSheet
          have hs : s = sheet := by omega
          have hcell : c = cell := by omega
          subst hs; subst hcell
          simp at hit; exact hit.symm
        · exact fresh s c shown hc hit
  · intro book reverse s c shown _ hit
    simp at hit

/-! ## Desired specs, fourth batch -/

private theorem order_covers (size afterCell i : Nat) (h : i < size) : i ∈ Presentation.findOrder size afterCell := by
  unfold Presentation.findOrder
  rw [List.mem_map]
  refine ⟨(i + size - (afterCell+1) % size) % size, ?_, ?_⟩
  · exact List.mem_range.mpr (Nat.mod_lt _ (by omega))
  · have r : (afterCell+1) % size < size := Nat.mod_lt _ (by omega)
    have e : afterCell + (i + size - (afterCell+1) % size) % size + 1 = (afterCell+1) + (i + size - (afterCell+1) % size) % size := by omega
    rw [e, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have d := Nat.div_add_mod (afterCell+1) size
    have key : afterCell + 1 + (i + size - (afterCell + 1) % size) = size * ((afterCell+1)/size) + (i + size) := by
      generalize size * ((afterCell+1)/size) = q at d
      omega
    rw [key, Nat.mul_add_mod, Nat.add_mod_right, Nat.mod_eq_of_lt h]

theorem find_misses_nothing : LeanCalcSpec.find_misses_nothing := by
  unfold LeanCalcSpec.find_misses_nothing
  intro m query afterCell
  unfold Presentation.findCell
  refine ⟨?_, ?_, fun cell h => order_covers _ _ cell h⟩
  · intro i h
    split at h
    · simp at h
    · have found := List.find?_some h
      have mem := List.mem_of_find?_eq_some h
      unfold Presentation.findOrder at mem
      rw [List.mem_map] at mem
      obtain ⟨k, hk, rfl⟩ := mem
      exact ⟨found, Nat.mod_lt _ (by have := List.mem_range.mp hk; omega)⟩
  · intro h
    split at h
    · rename_i e; left; simpa using e
    · right
      intro i hi
      have none := List.find?_eq_none.mp h i (order_covers _ _ i hi)
      simpa using none

theorem typed_text_is_stored_exactly : LeanCalcSpec.typed_text_is_stored_exactly := by
  unfold LeanCalcSpec.typed_text_is_stored_exactly
  intro turn typed next fits noNul inView accepted
  have short : ¬ 4096 < typed.length := by omega
  by_cases changed : ((edit turn.state.workbook turn.state.selection.cell typed).book != turn.state.workbook.book) = true
  · have ok := accepted changed
    simp [commit, returnHome, editHome, inView, tk, Engine.ask, Answer.asText, bind, StateT.bind, Except.bind, next, short, noNul,
      pure, StateT.pure, Except.pure, selected, model, Field.get, Field.set, changed, ok,
      unwrap, discard]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · simp [commit, returnHome, editHome, inView, tk, Engine.ask, Answer.asText, bind, StateT.bind, Except.bind, next, short, noNul,
      pure, StateT.pure, Except.pure, selected, model, Field.get, Field.set, changed]

theorem failed_or_cancelled_save_is_not_recorded : LeanCalcSpec.failed_or_cancelled_save_is_not_recorded := by
  unfold LeanCalcSpec.failed_or_cancelled_save_is_not_recorded
  constructor
  · intro turn path expected observed bytes message unchangedOnDisk writeFailed
    simp [finishSave, atomicWrite, unchangedOnDisk]
    simp [Engine.ask, bind, StateT.bind, Except.bind, writeFailed, Engine.fail, pure, StateT.pure, Except.pure]
  · intro turn old
    simp [saveToPath, pure, StateT.pure, Except.pure]

/-! ## Every change to the workbook is a recorded step -/

private def workbookOf (s : State) : Phase2.Model := s.workbook
private def TracksFrom (m : Phase2.Model) {α : Type} (x : Engine α) : Prop :=
  ∀ turn : Turn, turn.state.workbook = m →
    match x turn with
    | .ok (_, after) => LeanCalcSpec.WorkbookSteps m after.state.workbook
    | .error _ => True
private def Tracks {α : Type} (x : Engine α) : Prop := ∀ m, TracksFrom m x

private theorem LeanCalcSpec.WorkbookSteps.trans {a b c : Phase2.Model} (h1 : LeanCalcSpec.WorkbookSteps a b) (h2 : LeanCalcSpec.WorkbookSteps b c) : LeanCalcSpec.WorkbookSteps a c := by
  induction h2 with
  | refl => exact h1
  | tail _ step ih => exact .tail ih step

namespace TracksFrom
variable {α γ : Type} {m : Phase2.Model}

private theorem ofKeeps {x : Engine α} (h : Keeps workbookOf x) : TracksFrom m x := by
  intro turn hm
  have h1 := h turn
  cases hxt : x turn with
  | error e => trivial
  | ok r =>
    rw [hxt] at h1
    have e : r.2.state.workbook = m := h1.trans hm
    show LeanCalcSpec.WorkbookSteps m r.2.state.workbook
    rw [e]; exact .refl _

private theorem bindAll {x : Engine α} {f : α → Engine γ} (hx : Tracks x) (hf : ∀ a, Tracks (f a)) :
    TracksFrom m (x >>= f) := by
  intro turn hm
  have h1 := hx m turn hm
  have key : (x >>= f) turn = (x turn >>= fun p => f p.1 p.2) := rfl
  rw [key]
  cases hxt : x turn with
  | error e => trivial
  | ok r =>
    rw [hxt] at h1
    have h2 := hf r.1 r.2.state.workbook r.2 rfl
    show match f r.1 r.2 with | .ok (_, after) => LeanCalcSpec.WorkbookSteps m after.state.workbook | .error _ => True
    cases hft : f r.1 r.2 with
    | error e => trivial
    | ok r2 => rw [hft] at h2; exact LeanCalcSpec.WorkbookSteps.trans h1 h2

private theorem bindKeep {x : Engine α} {f : α → Engine γ} (hx : Keeps workbookOf x) (hf : ∀ a, TracksFrom m (f a)) :
    TracksFrom m (x >>= f) := by
  intro turn hm
  have h1 := hx turn
  have key : (x >>= f) turn = (x turn >>= fun p => f p.1 p.2) := rfl
  rw [key]
  cases hxt : x turn with
  | error e => trivial
  | ok r =>
    rw [hxt] at h1
    exact hf r.1 r.2 (h1.trans hm)

private theorem bindGet {f : Phase2.Model → Engine γ} (hf : TracksFrom m (f m)) :
    TracksFrom m (model.get >>= f) := by
  intro turn hm
  have h := hf turn hm
  have key : (model.get >>= f) turn = f turn.state.workbook turn := rfl
  rw [key, hm]; exact h

private theorem bindSet {v : Phase2.Model} {f : Unit → Engine γ} (step : LeanCalcSpec.WorkbookStep m v) (hf : TracksFrom v (f ())) :
    TracksFrom m (model.set v >>= f) := by
  intro turn hm
  have h := hf {turn with state := {turn.state with workbook := v}} rfl
  have key : (model.set v >>= f) turn = f () {turn with state := {turn.state with workbook := v}} := rfl
  rw [key]
  cases hft : f () {turn with state := {turn.state with workbook := v}} with
  | error e => trivial
  | ok r => rw [hft] at h; exact LeanCalcSpec.WorkbookSteps.trans (.tail (.refl _) step) h

private theorem set {v : Phase2.Model} (step : LeanCalcSpec.WorkbookStep m v) : TracksFrom m (model.set v) := by
  intro turn hm
  exact .tail (.refl _) step

private theorem bindModify {g : Phase2.Model → Phase2.Model} {f : Unit → Engine γ} (step : LeanCalcSpec.WorkbookStep m (g m))
    (hf : TracksFrom (g m) (f ())) : TracksFrom m (model.modify g >>= f) := by
  intro turn hm
  have h := hf {turn with state := {turn.state with workbook := g m}} rfl
  have key : (model.modify g >>= f) turn = f () {turn with state := {turn.state with workbook := g turn.state.workbook}} := rfl
  rw [key, hm]
  cases hft : f () {turn with state := {turn.state with workbook := g m}} with
  | error e => trivial
  | ok r => rw [hft] at h; exact LeanCalcSpec.WorkbookSteps.trans (.tail (.refl _) step) h

private theorem bindUnwrap {e : Except String α} {f : α → Engine γ} (hf : ∀ v, e = .ok v → TracksFrom m (f v)) :
    TracksFrom m (unwrap e >>= f) := by
  cases e with
  | error msg => intro turn _; trivial
  | ok v => exact hf v rfl

private theorem tryCatch {x : Engine α} {handler : String → Engine α} (hx : TracksFrom m x)
    (hh : ∀ msg, TracksFrom m (handler msg)) : TracksFrom m (MonadExcept.tryCatch x handler) := by
  intro turn hm
  have key : (MonadExcept.tryCatch x handler) turn =
      (match x turn with | .error (.error message) => handler message turn | other => other) := rfl
  rw [key]
  have h1 := hx turn hm
  cases hxt : x turn with
  | ok r => rw [hxt] at h1; exact h1
  | error e =>
    cases e with
    | error msg => exact hh msg turn hm
    | need told q => trivial
end TracksFrom

private theorem Tracks.apply {α : Type} {x : Engine α} {m : Phase2.Model} (h : Tracks x) : TracksFrom m x := h m
private theorem Tracks.mk {α : Type} {x : Engine α} (h : ∀ m, TracksFrom m x) : Tracks x := h
private theorem Tracks.pure {α : Type} (a : α) : Tracks (Pure.pure a : Engine α) := fun _ => TracksFrom.ofKeeps (Keeps.pure a)
private theorem TracksFrom.discard {α : Type} {x : Engine α} {m : Phase2.Model} (h : Tracks x) : TracksFrom m (discard x) :=
  TracksFrom.bindAll h (fun _ => Tracks.pure _)
private theorem Tracks.forInList {σ δ : Type} (l : List δ) (init : σ) (f : δ → σ → Engine (ForInStep σ))
    (hf : ∀ a s, Tracks (f a s)) : Tracks (forIn l init f) := by
  induction l generalizing init with
  | nil => exact Tracks.pure init
  | cons a l ih =>
    rw [List.forIn_cons]
    intro m
    refine TracksFrom.bindAll (hf a init) ?_
    intro r
    cases r with
    | done b => exact Tracks.pure b
    | yield b => exact ih b
private theorem Tracks.forInRange {σ : Type} (r : Std.Legacy.Range) (init : σ) (f : Nat → σ → Engine (ForInStep σ))
    (hf : ∀ a s, Tracks (f a s)) : Tracks (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact Tracks.forInList _ _ _ hf
private theorem Tracks.forInArray {σ δ : Type} (xs : Array δ) (init : σ) (f : δ → σ → Engine (ForInStep σ))
    (hf : ∀ a s, Tracks (f a s)) : Tracks (forIn xs init f) := by
  rw [← Array.forIn_toList]; exact Tracks.forInList _ _ _ hf

local syntax "tracks_known" : tactic
local macro_rules | `(tactic| tracks_known) => `(tactic| assumption)
local syntax "step_goal" : tactic
local macro "tracks_step" : tactic => `(tactic| first
  | with_reducible intro _
  | (with_reducible apply Tracks.mk)
  | (with_reducible refine TracksFrom.bindGet ?_)
  | ((with_reducible refine TracksFrom.bindSet ?step ?_); case step => step_goal)
  | ((with_reducible refine TracksFrom.bindModify ?step ?_); case step => step_goal)
  | ((with_reducible refine TracksFrom.set ?step); case step => step_goal)
  | (with_reducible refine TracksFrom.bindUnwrap ?_)
  | (refine TracksFrom.ofKeeps ?hkeep; case hkeep => (keeps; done))
  | ((with_reducible refine TracksFrom.bindKeep ?hx ?_); case hx => (keeps; done))
  | ((with_reducible refine TracksFrom.bindAll ?hx ?_); case hx => with_reducible tracks_known)
  | (with_reducible refine (Tracks.forInList _ _ _ ?_ _))
  | (with_reducible refine (Tracks.forInRange _ _ _ ?_ _))
  | (with_reducible refine (Tracks.forInArray _ _ _ ?_ _))
  | (with_reducible refine TracksFrom.tryCatch ?_ ?_)
  | ((with_reducible refine Tracks.apply ?hx); case hx => with_reducible tracks_known)
  | ((with_reducible refine TracksFrom.discard ?hx); case hx => with_reducible tracks_known)
  | with_reducible split
  | with_reducible (dsimp only))
local macro "tracks" : tactic => `(tactic| repeat tracks_step)
private theorem E : LeanCalcSpec.every_edit_can_be_undone := every_edit_can_be_undone
private theorem updateBook_step (m : Phase2.Model) (b : Phase2.Book) (a : Nat) : LeanCalcSpec.WorkbookStep m (Phase2.updateBook m b a) := by
  refine Or.inl ?_
  unfold Phase2.updateBook
  split
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr rfl
local macro_rules | `(tactic| step_goal) => `(tactic| first
  | exact updateBook_step _ _ _
  | exact Or.inl (E.1 _ _ _)
  | exact Or.inl (E.2.1 _ _)
  | exact Or.inl (E.2.2.1 _ _ _)
  | exact Or.inl (E.2.2.2.1 _ _ _ _)
  | exact Or.inr (Or.inl rfl)
  | exact Or.inr (Or.inr (Or.inl rfl))
  | exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
  | exact Or.inl (E.2.2.2.2.1 _ _ _ _ _ (by assumption))
  | exact Or.inl (E.2.2.2.2.2.1 _ _ _ _ _ (by assumption))
  | exact Or.inl (E.2.2.2.2.2.2.1 _ _ _ _ (by assumption))
  | exact Or.inl (E.2.2.2.2.2.2.2.1 _ _ _ _ _ (by assumption))
  | exact Or.inl (E.2.2.2.2.2.2.2.2.1 _ _ _ _ _ (by assumption))
  | exact Or.inl (E.2.2.2.2.2.2.2.2.2.1 _ _ _ _ (by assumption))
  | exact Or.inl (E.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ _ (by assumption))
  | exact Or.inl (E.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ (by assumption))
  | exact Or.inl (E.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ (by assumption))
  | exact Or.inl (E.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ (by assumption))
  | exact Or.inl (E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ (by assumption))
  | exact Or.inl (E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ (by assumption))
  | exact Or.inl (E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ _ _ _ (by assumption))
  | exact Or.inl (E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ (by assumption))
  | exact Or.inl (E.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ _ _ (by assumption)))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_tk (args : Array String) : Keeps workbookOf (tk args) := by
  unfold tk; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_tk _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_cmd (args : Array String) : Keeps workbookOf (cmd args) := by
  unfold cmd; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_cmd _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_script (s : String) : Keeps workbookOf (script s) := by
  unfold script; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_script _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_cmdIfDefined (args : Array String) : Keeps workbookOf (cmdIfDefined args) := by
  unfold cmdIfDefined; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_cmdIfDefined _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_realPath (path : String) : Keeps workbookOf (realPath path) := by
  unfold realPath; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_realPath _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_fileKind (path : String) : Keeps workbookOf (fileKind path) := by
  unfold fileKind; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_fileKind _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_fileSize (path : String) : Keeps workbookOf (fileSize path) := by
  unfold fileSize; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_fileSize _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_readOptional (path : String) : Keeps workbookOf (readOptional path) := by
  unfold readOptional; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_readOptional _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_readBinFile (path : String) : Keeps workbookOf (readBinFile path) := by
  unfold readBinFile; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_readBinFile _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_atomicWrite (path : String) (bytes : ByteArray) : Keeps workbookOf (atomicWrite path bytes) := by
  unfold atomicWrite; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_atomicWrite _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_FileFormats_read (path : String) (bytes : ByteArray) : Keeps workbookOf (FileFormats.read path bytes) := by
  unfold FileFormats.read; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_FileFormats_read _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_FileFormats_isOurs (path : String) : Keeps workbookOf (FileFormats.isOurs path) := by
  unfold FileFormats.isOurs; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_FileFormats_isOurs _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_FileFormats_bytes (m : Phase2.Model) (path : String) (delimiter : Char) (created : Bool) : Keeps workbookOf (FileFormats.bytes m path delimiter created) := by
  unfold FileFormats.bytes; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_FileFormats_bytes _ _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_FileFormats_pdf (m : Phase2.Model) : Keeps workbookOf (FileFormats.pdf m) := by
  unfold FileFormats.pdf; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_FileFormats_pdf _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_currentRect  : Keeps workbookOf (currentRect ) := by
  unfold currentRect; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_currentRect)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_paintSelection  : Keeps workbookOf (paintSelection ) := by
  unfold paintSelection; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_paintSelection)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_paintFormulaRange (cells : List Nat) : Keeps workbookOf (paintFormulaRange cells) := by
  unfold paintFormulaRange; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_paintFormulaRange _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_clearFormulaPick  : Keeps workbookOf (clearFormulaPick ) := by
  unfold clearFormulaPick; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_clearFormulaPick)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem t_updateFormulaPick (p : FormulaPick) : Tracks (updateFormulaPick p) := by
  unfold updateFormulaPick; tracks
local macro_rules | `(tactic| tracks_known) => `(tactic| exact t_updateFormulaPick _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem t_startFormulaPick (row col : Nat) (widget : String) (caret : Nat) (selection : Option (Nat × Nat)) : Tracks (startFormulaPick row col widget caret selection) := by
  unfold startFormulaPick; tracks
local macro_rules | `(tactic| tracks_known) => `(tactic| exact t_startFormulaPick _ _ _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem t_extendFormulaPick (row col : Nat) : Tracks (extendFormulaPick row col) := by
  unfold extendFormulaPick; tracks
local macro_rules | `(tactic| tracks_known) => `(tactic| exact t_extendFormulaPick _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_finishFormulaPick  : Keeps workbookOf (finishFormulaPick ) := by
  unfold finishFormulaPick; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_finishFormulaPick)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_refreshValues  : Keeps workbookOf (refreshValues ) := by
  unfold refreshValues; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_refreshValues)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_refreshStyles  : Keeps workbookOf (refreshStyles ) := by
  unfold refreshStyles; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_refreshStyles)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_promptArg (supplied : Option String) (title : String) (initial : String) : Keeps workbookOf (promptArg supplied title initial) := by
  unfold promptArg; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_promptArg _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_refreshConditions  : Keeps workbookOf (refreshConditions ) := by
  unfold refreshConditions; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_refreshConditions)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem t_showObjects  : Tracks (showObjects ) := by
  unfold showObjects; tracks
local macro_rules | `(tactic| tracks_known) => `(tactic| exact t_showObjects)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_refreshFilter  : Keeps workbookOf (refreshFilter ) := by
  unfold refreshFilter; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_refreshFilter)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_refresh  : Keeps workbookOf (refresh ) := by
  unfold refresh; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_refresh)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem t_beginCellEdit (replacement : Option String) : Tracks (beginCellEdit replacement) := by
  unfold beginCellEdit; tracks
local macro_rules | `(tactic| tracks_known) => `(tactic| exact t_beginCellEdit _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_setupGridStyle  : Keeps workbookOf (setupGridStyle ) := by
  unfold setupGridStyle; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_setupGridStyle)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_saveChecked (path : String) (expected : Option ByteArray) (sheet : Sheet) : Keeps workbookOf (saveChecked path expected sheet) := by
  unfold saveChecked; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_saveChecked _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem t_restoreWindowSize  : Tracks (restoreWindowSize ) := by
  unfold restoreWindowSize; tracks
local macro_rules | `(tactic| tracks_known) => `(tactic| exact t_restoreWindowSize)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem t_rememberWindowSize  : Tracks (rememberWindowSize ) := by
  unfold rememberWindowSize; tracks
local macro_rules | `(tactic| tracks_known) => `(tactic| exact t_rememberWindowSize)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem t_returnHome  : Tracks (returnHome ) := by
  unfold returnHome; tracks
local macro_rules | `(tactic| tracks_known) => `(tactic| exact t_returnHome)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem t_commit  : Tracks (commit ) := by
  unfold commit; tracks
local macro_rules | `(tactic| tracks_known) => `(tactic| exact t_commit)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_chooseSavePath (old : String) : Keeps workbookOf (chooseSavePath old) := by
  unfold chooseSavePath; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_chooseSavePath _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_finishSave (path : String) (expected observed : Option ByteArray) (bytes : ByteArray) : Keeps workbookOf (finishSave path expected observed bytes) := by
  unfold finishSave; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_finishSave _ _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_encodeThenSave (m : Phase2.Model) (path : String) (expected : Option ByteArray) (delimiter : Char) (ours : Bool) : Keeps workbookOf (encodeThenSave m path expected delimiter ours) := by
  unfold encodeThenSave; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_encodeThenSave _ _ _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_saveToPath (old path : String) : Keeps workbookOf (saveToPath old path) := by
  unfold saveToPath; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_saveToPath _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem t_saveFile (saveAs : Bool) : Tracks (saveFile saveAs) := by
  unfold saveFile; tracks
local macro_rules | `(tactic| tracks_known) => `(tactic| exact t_saveFile _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem t_mayDiscard  : Tracks (mayDiscard ) := by
  unfold mayDiscard; tracks
local macro_rules | `(tactic| tracks_known) => `(tactic| exact t_mayDiscard)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_readDocument (path : String) : Keeps workbookOf (readDocument path) := by
  unfold readDocument; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_readDocument _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem w_readText (path : String) : Keeps workbookOf (readText path) := by
  unfold readText; keeps
local macro_rules | `(tactic| keeps_known) => `(tactic| exact w_readText _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem t_selectWhole (kind : String) : Tracks (selectWhole kind) := by
  unfold selectWhole; tracks
local macro_rules | `(tactic| tracks_known) => `(tactic| exact t_selectWhole _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem t_goToSheet (index : Nat) : Tracks (goToSheet index) := by
  unfold goToSheet; tracks
local macro_rules | `(tactic| tracks_known) => `(tactic| exact t_goToSheet _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem t_switchSheet (next : Bool) : Tracks (switchSheet next) := by
  unfold switchSheet; tracks
local macro_rules | `(tactic| tracks_known) => `(tactic| exact t_switchSheet _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem t_columnWidth (auto : Bool) (column : Option Nat) (requested : Nat) : Tracks (columnWidth auto column requested) := by
  unfold columnWidth; tracks
local macro_rules | `(tactic| tracks_known) => `(tactic| exact t_columnWidth _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem t_alignOrWidth (kind requested : String) : Tracks (alignOrWidth kind requested) := by
  unfold alignOrWidth; tracks
local macro_rules | `(tactic| tracks_known) => `(tactic| exact t_alignOrWidth _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem t_findCommand (kind : String) (supplied : Option String) : Tracks (findCommand kind supplied) := by
  unfold findCommand; tracks
local macro_rules | `(tactic| tracks_known) => `(tactic| exact t_findCommand _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem t_sheetName (rename : Bool) (supplied : Option String) : Tracks (sheetName rename supplied) := by
  unfold sheetName; tracks
local macro_rules | `(tactic| tracks_known) => `(tactic| exact t_sheetName _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem t_copyOrCut (cut : Bool) : Tracks (copyOrCut cut) := by
  unfold copyOrCut; tracks
local macro_rules | `(tactic| tracks_known) => `(tactic| exact t_copyOrCut _)
private theorem transferStyles_step (next m : Phase2.Model) (source : Phase2.Book) (sourceSheet : Nat) (rect : Phase2.Rect) (dest : Nat) (cut : Bool) :
    LeanCalcSpec.WorkbookStep m (Presentation.transferStyles next source sourceSheet rect dest cut (some m)) := by
  have h : ∃ b a, Presentation.transferStyles next source sourceSheet rect dest cut (some m) = Phase2.updateBook m b a := by
    unfold Presentation.transferStyles
    cases cut <;> exact ⟨_, _, rfl⟩
  obtain ⟨b, a, e⟩ := h
  rw [e]; exact updateBook_step _ _ _
private theorem transferRepeatedStyles_step (next before : Phase2.Model) (source : Phase2.Book) (sourceSheet : Nat) (sourceRect targetRect : Phase2.Rect) :
    LeanCalcSpec.WorkbookStep before (Presentation.transferRepeatedStyles next before source sourceSheet sourceRect targetRect) := by
  have h : ∃ b a, Presentation.transferRepeatedStyles next before source sourceSheet sourceRect targetRect = Phase2.updateBook before b a := ⟨_, _, rfl⟩
  obtain ⟨b, a, e⟩ := h
  rw [e]; exact updateBook_step _ _ _
private theorem TracksFrom.bindPure {α γ : Type} {m : Phase2.Model} {v : α} {f : α → Engine γ} (h : TracksFrom m (f v)) :
    TracksFrom m (Pure.pure v >>= f) := h
local macro_rules | `(tactic| step_goal) => `(tactic| first
  | exact transferStyles_step _ _ _ _ _ _ _
  | exact transferRepeatedStyles_step _ _ _ _ _ _
  | (exfalso; simp_all; done))
/-- Sheet > Add 1,000 more rows is a recorded step: refused, or one `updateBook`. -/
private theorem addRows_step {m v : Phase2.Model} (h : Phase2.addRows m = .ok v) : LeanCalcSpec.WorkbookStep m v := by
  unfold Phase2.addRows at h
  by_cases full : m.sheet.size ≥ maxCells
  · simp only [full] at h
    cases h
  · simp only [full] at h
    cases h
    exact updateBook_step _ _ _
local macro_rules | `(tactic| step_goal) => `(tactic| exact addRows_step (by assumption))
local macro "tracks_step2" : tactic => `(tactic| first
  | with_reducible intro _
  | (with_reducible apply Tracks.mk)
  | (with_reducible refine TracksFrom.bindGet ?_)
  | ((with_reducible refine TracksFrom.bindSet ?step ?_); case step => step_goal)
  | ((with_reducible refine TracksFrom.set ?step); case step => step_goal)
  | (with_reducible refine TracksFrom.bindUnwrap ?_)
  | (with_reducible refine TracksFrom.bindPure ?_)
  | (refine TracksFrom.ofKeeps ?hkeep; case hkeep => (keeps; done))
  | with_reducible split
  | ((with_reducible refine TracksFrom.bindKeep ?hx ?_); case hx => (keeps; done))
  | ((with_reducible refine TracksFrom.bindAll ?hx ?_); case hx => with_reducible tracks_known)
  | with_reducible (dsimp only))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
private theorem t_applyCommand (c : _root_.Command) (h : ¬ LeanCalcSpec.MayReplaceWorkbook c) :
    Tracks (applyCommand c) := by
  cases c <;>
    first
    | (exfalso; exact h trivial)
    | (simp only [applyCommand]; tracks; done)
    | (simp only [applyCommand]; (repeat tracks_step2); done)
    | (unfold applyCommand; tracks; done)

theorem every_change_is_a_recorded_step : LeanCalcSpec.every_change_is_a_recorded_step := by
  unfold LeanCalcSpec.every_change_is_a_recorded_step
  intro state command answers ordinary
  have tracked := t_applyCommand command ordinary state.workbook
    {state := {state with pending := none}, answers := answers} rfl
  unfold advance
  have same : (applyCommand command).run {state := {state with pending := none}, answers := answers} =
      applyCommand command {state := {state with pending := none}, answers := answers} := rfl
  rw [same]
  cases run : applyCommand command {state := {state with pending := none}, answers := answers} with
  | ok r => rw [run] at tracked; exact tracked
  | error halt => cases halt <;> exact .refl _

/-! ## Every command keeps the workbook valid -/

private def PresFrom (m : Phase2.Model) {α : Type} (x : Engine α) : Prop :=
  ∀ turn : Turn, turn.state.workbook = m → LeanCalcSpec.SoundWorkbook m →
    match x turn with
    | .ok (_, after) => LeanCalcSpec.SoundWorkbook after.state.workbook
    | .error _ => True
private def Pres {α : Type} (x : Engine α) : Prop := ∀ m, PresFrom m x

namespace PresFrom
variable {α γ : Type} {m : Phase2.Model}

private theorem ofKeeps {x : Engine α} (h : Keeps workbookOf x) : PresFrom m x := by
  intro turn hm inv
  have h1 := h turn
  cases hxt : x turn with
  | error e => trivial
  | ok r =>
    rw [hxt] at h1
    have e : r.2.state.workbook = m := h1.trans hm
    show LeanCalcSpec.SoundWorkbook r.2.state.workbook
    rw [e]; exact inv

private theorem bindAll {x : Engine α} {f : α → Engine γ} (hx : Pres x) (hf : ∀ a, Pres (f a)) :
    PresFrom m (x >>= f) := by
  intro turn hm inv
  have h1 := hx m turn hm inv
  have key : (x >>= f) turn = (x turn >>= fun p => f p.1 p.2) := rfl
  rw [key]
  cases hxt : x turn with
  | error e => trivial
  | ok r =>
    rw [hxt] at h1
    exact hf r.1 r.2.state.workbook r.2 rfl h1

private theorem bindKeep {x : Engine α} {f : α → Engine γ} (hx : Keeps workbookOf x) (hf : ∀ a, PresFrom m (f a)) :
    PresFrom m (x >>= f) := by
  intro turn hm inv
  have h1 := hx turn
  have key : (x >>= f) turn = (x turn >>= fun p => f p.1 p.2) := rfl
  rw [key]
  cases hxt : x turn with
  | error e => trivial
  | ok r =>
    rw [hxt] at h1
    exact hf r.1 r.2 (h1.trans hm) inv

private theorem bindGet {f : Phase2.Model → Engine γ} (hf : PresFrom m (f m)) :
    PresFrom m (model.get >>= f) := by
  intro turn hm inv
  have h := hf turn hm inv
  have key : (model.get >>= f) turn = f turn.state.workbook turn := rfl
  rw [key, hm]; exact h

private theorem bindSet {v : Phase2.Model} {f : Unit → Engine γ} (step : LeanCalcSpec.SoundWorkbook m → LeanCalcSpec.SoundWorkbook v) (hf : PresFrom v (f ())) :
    PresFrom m (model.set v >>= f) := by
  intro turn hm inv
  exact hf {turn with state := {turn.state with workbook := v}} rfl (step inv)

private theorem set {v : Phase2.Model} (step : LeanCalcSpec.SoundWorkbook m → LeanCalcSpec.SoundWorkbook v) : PresFrom m (model.set v) := by
  intro turn hm inv
  exact step inv

private theorem bindModify {g : Phase2.Model → Phase2.Model} {f : Unit → Engine γ} (step : LeanCalcSpec.SoundWorkbook m → LeanCalcSpec.SoundWorkbook (g m))
    (hf : PresFrom (g m) (f ())) : PresFrom m (model.modify g >>= f) := by
  intro turn hm inv
  have h := hf {turn with state := {turn.state with workbook := g m}} rfl (step inv)
  have key : (model.modify g >>= f) turn = f () {turn with state := {turn.state with workbook := g turn.state.workbook}} := rfl
  rw [key, hm]; exact h

private theorem bindUnwrap {e : Except String α} {f : α → Engine γ} (hf : ∀ v, e = .ok v → PresFrom m (f v)) :
    PresFrom m (unwrap e >>= f) := by
  cases e with
  | error msg => intro turn _ _; trivial
  | ok v => exact hf v rfl

private theorem bindChecked {e : Except String α} {f : Unit → Engine γ} (hf : ∀ v, e = .ok v → PresFrom m (f ())) :
    PresFrom m (discard (unwrap e) >>= f) := by
  cases e with
  | error msg => intro turn _ _; trivial
  | ok v => exact hf v rfl

private theorem tryCatch {x : Engine α} {handler : String → Engine α} (hx : PresFrom m x)
    (hh : ∀ msg, PresFrom m (handler msg)) : PresFrom m (MonadExcept.tryCatch x handler) := by
  intro turn hm inv
  have key : (MonadExcept.tryCatch x handler) turn =
      (match x turn with | .error (.error message) => handler message turn | other => other) := rfl
  rw [key]
  have h1 := hx turn hm inv
  cases hxt : x turn with
  | ok r => rw [hxt] at h1; exact h1
  | error e =>
    cases e with
    | error msg => exact hh msg turn hm inv
    | need told q => trivial

private theorem bindPure {v : α} {f : α → Engine γ} (h : PresFrom m (f v)) : PresFrom m (Pure.pure v >>= f) := h
end PresFrom

private theorem Pres.apply {α : Type} {x : Engine α} {m : Phase2.Model} (h : Pres x) : PresFrom m x := h m
private theorem Pres.mk {α : Type} {x : Engine α} (h : ∀ m, PresFrom m x) : Pres x := h
private theorem Pres.pure {α : Type} (a : α) : Pres (Pure.pure a : Engine α) := fun _ => PresFrom.ofKeeps (Keeps.pure a)
private theorem PresFrom.discard {α : Type} {x : Engine α} {m : Phase2.Model} (h : Pres x) : PresFrom m (discard x) :=
  PresFrom.bindAll h (fun _ => Pres.pure _)
private theorem Pres.forInList {σ δ : Type} (l : List δ) (init : σ) (f : δ → σ → Engine (ForInStep σ))
    (hf : ∀ a s, Pres (f a s)) : Pres (forIn l init f) := by
  induction l generalizing init with
  | nil => exact Pres.pure init
  | cons a l ih =>
    rw [List.forIn_cons]
    intro m
    refine PresFrom.bindAll (hf a init) ?_
    intro r
    cases r with
    | done b => exact Pres.pure b
    | yield b => exact ih b
private theorem Pres.forInRange {σ : Type} (r : Std.Legacy.Range) (init : σ) (f : Nat → σ → Engine (ForInStep σ))
    (hf : ∀ a s, Pres (f a s)) : Pres (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact Pres.forInList _ _ _ hf
private theorem Pres.forInArray {σ δ : Type} (xs : Array δ) (init : σ) (f : δ → σ → Engine (ForInStep σ))
    (hf : ∀ a s, Pres (f a s)) : Pres (forIn xs init f) := by
  rw [← Array.forIn_toList]; exact Pres.forInList _ _ _ hf

local syntax "pres_known" : tactic
local macro_rules | `(tactic| pres_known) => `(tactic| assumption)
local syntax "inv_goal" : tactic
local macro "pres_step" : tactic => `(tactic| first
  | with_reducible intro _
  | (with_reducible apply Pres.mk)
  | (with_reducible refine PresFrom.bindGet ?_)
  | ((with_reducible refine PresFrom.bindSet ?step ?_); case step => (intro inv; inv_goal))
  | ((with_reducible refine PresFrom.bindModify ?step ?_); case step => (intro inv; inv_goal))
  | ((with_reducible refine PresFrom.set ?step); case step => (intro inv; inv_goal))
  | (with_reducible refine PresFrom.bindChecked ?_)
  | (with_reducible refine PresFrom.bindUnwrap ?_)
  | (refine PresFrom.ofKeeps ?hkeep; case hkeep => (keeps; done))
  | ((with_reducible refine PresFrom.bindKeep ?hx ?_); case hx => (keeps; done))
  | ((with_reducible refine PresFrom.bindAll ?hx ?_); case hx => with_reducible pres_known)
  | (with_reducible refine (Pres.forInList _ _ _ ?_ _))
  | (with_reducible refine (Pres.forInRange _ _ _ ?_ _))
  | (with_reducible refine (Pres.forInArray _ _ _ ?_ _))
  | (with_reducible refine PresFrom.tryCatch ?_ ?_)
  | ((with_reducible refine Pres.apply ?hx); case hx => with_reducible pres_known)
  | ((with_reducible refine PresFrom.discard ?hx); case hx => with_reducible pres_known)
  | with_reducible split
  | with_reducible (dsimp only))
local macro "pres" : tactic => `(tactic| repeat pres_step)
local macro "pres_step2" : tactic => `(tactic| first
  | with_reducible intro _
  | (with_reducible apply Pres.mk)
  | (with_reducible refine PresFrom.bindGet ?_)
  | ((with_reducible refine PresFrom.bindSet ?step ?_); case step => (intro inv; inv_goal))
  | ((with_reducible refine PresFrom.set ?step); case step => (intro inv; inv_goal))
  | (with_reducible refine PresFrom.bindUnwrap ?_)
  | (with_reducible refine PresFrom.bindChecked ?_)
  | (with_reducible refine PresFrom.bindPure ?_)
  | (refine PresFrom.ofKeeps ?hkeep; case hkeep => (keeps; done))
  | with_reducible split
  | ((with_reducible refine PresFrom.bindKeep ?hx ?_); case hx => (keeps; done))
  | ((with_reducible refine PresFrom.bindAll ?hx ?_); case hx => with_reducible pres_known)
  | with_reducible (dsimp only))

section
open Phase2

private theorem inv_updateBook {m : Phase2.Model} {b : Book} (a : Nat) (hm : LeanCalcSpec.SoundWorkbook m) (hb : validateBook b = .ok ()) :
    LeanCalcSpec.SoundWorkbook (updateBook m b a) := by
  unfold updateBook
  split
  · exact hm
  · refine ⟨hb, ?_, by simp⟩
    intro s hs
    have mem := List.mem_of_mem_take hs
    cases mem with
    | head => exact hm.1
    | tail _ h => exact hm.2.1 s h
private theorem inv_updateBook' {m : Phase2.Model} {b : Book} {a : Nat} (hm : LeanCalcSpec.SoundWorkbook m)
    (hb : validateBook (updateBook m b a).book = .ok ()) : LeanCalcSpec.SoundWorkbook (updateBook m b a) := by
  unfold updateBook at hb ⊢
  split
  · exact hm
  · rename_i h
    simp only [h] at hb
    refine ⟨hb, ?_, by simp⟩
    intro s hs
    have mem := List.mem_of_mem_take hs
    cases mem with
    | head => exact hm.1
    | tail _ h => exact hm.2.1 s h
private theorem inv_undo {m : Phase2.Model} (hm : LeanCalcSpec.SoundWorkbook m) : LeanCalcSpec.SoundWorkbook (undoModel m) := by
  unfold undoModel
  split
  · exact hm
  · rename_i s rest e
    refine ⟨hm.2.1 s (by simp [e]), fun t ht => hm.2.1 t (by simp [e, ht]), ?_⟩
    intro t ht
    cases ht with
    | head => exact hm.1
    | tail _ h => exact hm.2.2 t h
private theorem inv_redo {m : Phase2.Model} (hm : LeanCalcSpec.SoundWorkbook m) : LeanCalcSpec.SoundWorkbook (redoModel m) := by
  unfold redoModel
  split
  · exact hm
  · rename_i s rest e
    refine ⟨hm.2.2 s (by simp [e]), ?_, fun t ht => hm.2.2 t (by simp [e, ht])⟩
    intro t ht
    have mem := List.mem_of_mem_take ht
    cases mem with
    | head => exact hm.1
    | tail _ h => exact hm.2.1 t h
private theorem inv_undoEdit {m : Phase2.Model} (hm : LeanCalcSpec.SoundWorkbook m) : LeanCalcSpec.SoundWorkbook (undoEdit m) := inv_undo hm
private theorem inv_redoEdit {m : Phase2.Model} (hm : LeanCalcSpec.SoundWorkbook m) : LeanCalcSpec.SoundWorkbook (redoEdit m) := inv_redo hm
private theorem inv_active {m : Phase2.Model} (k : Nat) (hm : LeanCalcSpec.SoundWorkbook m) : LeanCalcSpec.SoundWorkbook {m with active := k} := hm
private theorem inv_edit_same {m : Phase2.Model} {i : Nat} {v : String} (hm : LeanCalcSpec.SoundWorkbook m)
    (same : ¬ ((edit m i v).book != m.book) = true) : LeanCalcSpec.SoundWorkbook (edit m i v) := by
  by_cases hc : (m.sheet[i]? == some v) = true
  · have e : edit m i v = m := by unfold edit editCell; simp only [hc, ↓reduceIte]
    rw [e]; exact hm
  · have shape : ∃ B, edit m i v = updateBook m B m.active := ⟨_, by unfold edit editCell; simp only [hc]; rfl⟩
    obtain ⟨B, e⟩ := shape
    rw [e] at same ⊢
    by_cases hb : (B == m.book) = true
    · unfold updateBook; simp only [hb, ↓reduceIte]; exact hm
    · exfalso; apply same
      unfold updateBook; simp only [hb]
      simp only [bne]
      simpa using hb
private theorem inv_edit {m : Phase2.Model} {i : Nat} {v : String} (hm : LeanCalcSpec.SoundWorkbook m)
    (hb : validateBook (edit m i v).book = .ok ()) : LeanCalcSpec.SoundWorkbook (edit m i v) := by
  unfold edit editCell at hb ⊢
  split
  · exact hm
  · rename_i h; simp only [h] at hb; exact inv_updateBook' hm hb
private theorem inv_clear {m : Phase2.Model} {r : Rect} (hm : LeanCalcSpec.SoundWorkbook m)
    (hb : validateBook (clearRect m r).book = .ok ()) : LeanCalcSpec.SoundWorkbook (clearRect m r) := by
  have shape : ∃ b a, clearRect m r = updateBook m b a := ⟨_, _, rfl⟩
  obtain ⟨b, a, e⟩ := shape
  rw [e] at hb ⊢; exact inv_updateBook' hm hb
private theorem inv_format {m : Phase2.Model} {r : Rect} {f : String} (hm : LeanCalcSpec.SoundWorkbook m)
    (hb : validateBook (Presentation.formatCells m r f).book = .ok ()) : LeanCalcSpec.SoundWorkbook (Presentation.formatCells m r f) := by
  have shape : ∃ b a, Presentation.formatCells m r f = updateBook m b a := ⟨_, _, rfl⟩
  obtain ⟨b, a, e⟩ := shape
  rw [e] at hb ⊢; exact inv_updateBook' hm hb
private theorem inv_column {m : Phase2.Model} {c w : Nat} {al : String} (hm : LeanCalcSpec.SoundWorkbook m)
    (hb : validateBook (Presentation.columnStyle m c w al).book = .ok ()) : LeanCalcSpec.SoundWorkbook (Presentation.columnStyle m c w al) := by
  have shape : ∃ b a, Presentation.columnStyle m c w al = updateBook m b a := ⟨_, _, rfl⟩
  obtain ⟨b, a, e⟩ := shape
  rw [e] at hb ⊢; exact inv_updateBook' hm hb

local macro "kept" hm:ident h:ident : tactic => `(tactic| (
  simp only [bind, Except.bind, pure, Except.pure] at $h:ident
  repeat (split at $h:ident <;> try (simp [throw, throwThe, MonadExceptOf.throw] at $h:ident))
  all_goals (try (cases $h:ident; first | exact inv_updateBook _ $hm (by assumption) | exact $hm))))

private theorem inv_pasteTable {m v : Phase2.Model} {d : Nat} {t : Table} {o : Option (Nat × Nat)} (hm : LeanCalcSpec.SoundWorkbook m) (h : pasteTable m d t o = .ok v) : LeanCalcSpec.SoundWorkbook v := by
  unfold pasteTable at h; kept hm h
private theorem inv_pasteSelection {m v : Phase2.Model} {r : Rect} {t : Table} {o : Option (Nat × Nat)} (hm : LeanCalcSpec.SoundWorkbook m) (h : pasteSelection m r t o = .ok v) : LeanCalcSpec.SoundWorkbook v := by
  unfold pasteSelection at h; kept hm h
  exact inv_pasteTable hm h
private theorem inv_moveRect {m v : Phase2.Model} {s : Nat} {r : Rect} {d : Nat} (hm : LeanCalcSpec.SoundWorkbook m) (h : moveRect m s r d = .ok v) : LeanCalcSpec.SoundWorkbook v := by
  unfold moveRect at h; kept hm h
private theorem inv_structure {m v : Phase2.Model} {a b : Bool} {p : Nat} (hm : LeanCalcSpec.SoundWorkbook m) (h : structureEdit m a b p = .ok v) : LeanCalcSpec.SoundWorkbook v := by
  unfold structureEdit at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · simp at h
  · rename_i book hb
    cases h
    refine inv_updateBook _ hm ?_
    unfold structureBook at hb
    simp only [bind, Except.bind, pure, Except.pure] at hb
    split at hb
    · simp at hb
    · split at hb
      · simp at hb
      · rename_i hv; cases hb; exact hv
private theorem inv_importCSV {m v : Phase2.Model} {t : String} {d : Char} (hm : LeanCalcSpec.SoundWorkbook m) (h : importCSV m t d = .ok v) : LeanCalcSpec.SoundWorkbook v := by
  unfold importCSV at h; kept hm h
private theorem inv_sort {m v : Phase2.Model} {r : Rect} {c : Nat} {d : Bool} (hm : LeanCalcSpec.SoundWorkbook m) (h : Presentation.sortRows m r c d = .ok v) : LeanCalcSpec.SoundWorkbook v := by
  unfold Presentation.sortRows at h; kept hm h
private theorem inv_rename {m v : Phase2.Model} {n : String} (hm : LeanCalcSpec.SoundWorkbook m) (h : renameSheet m n = .ok v) : LeanCalcSpec.SoundWorkbook v := by
  unfold renameSheet at h; kept hm h
  all_goals (generalize hv : Phase2.validateBook _ = checked at h; cases checked <;> simp at h; cases h; exact inv_updateBook _ hm hv)
private theorem inv_deleteSheet {m v : Phase2.Model} (hm : LeanCalcSpec.SoundWorkbook m) (h : deleteSheet m = .ok v) : LeanCalcSpec.SoundWorkbook v := by
  unfold deleteSheet at h; kept hm h
private theorem inv_addObject {m v : Phase2.Model} {o : SheetObject} (hm : LeanCalcSpec.SoundWorkbook m) (h : Features.addObject m o = .ok v) : LeanCalcSpec.SoundWorkbook v := by
  unfold Features.addObject at h; kept hm h
private theorem inv_removeObject {m v : Phase2.Model} {i : Nat} (hm : LeanCalcSpec.SoundWorkbook m) (h : Features.removeObject m i = .ok v) : LeanCalcSpec.SoundWorkbook v := by
  unfold Features.removeObject at h; kept hm h
private theorem inv_pivot {m v : Phase2.Model} {n : String} {r : Rect} {g w : Nat} {a : String} (hm : LeanCalcSpec.SoundWorkbook m) (h : Features.createPivot m n r g w a = .ok v) : LeanCalcSpec.SoundWorkbook v := by
  unfold Features.createPivot at h; kept hm h
private theorem inv_refreshPivot {m v : Phase2.Model} (hm : LeanCalcSpec.SoundWorkbook m) (h : Features.refreshPivot m = .ok v) : LeanCalcSpec.SoundWorkbook v := by
  unfold Features.refreshPivot at h; kept hm h
private theorem inv_importFunctions {m v : Phase2.Model} {t : String} (hm : LeanCalcSpec.SoundWorkbook m) (h : Features.importFunctions m t = .ok v) : LeanCalcSpec.SoundWorkbook v := by
  unfold Features.importFunctions at h; kept hm h

end

local macro_rules | `(tactic| inv_goal) => `(tactic| with_reducible first
  | exact inv_updateBook _ (by assumption) (by assumption)
  | exact inv_edit (by assumption) (by assumption)
  | exact inv_edit_same (by assumption) (by assumption)
  | exact inv_clear (by assumption) (by assumption)
  | exact inv_format (by assumption) (by assumption)
  | exact inv_column (by assumption) (by assumption)
  | exact inv_undoEdit (by assumption)
  | exact inv_redoEdit (by assumption)
  | exact inv_active _ (by assumption)
  | exact inv_pasteTable (by assumption) (by assumption)
  | exact inv_pasteSelection (by assumption) (by assumption)
  | exact inv_moveRect (by assumption) (by assumption)
  | exact inv_structure (by assumption) (by assumption)
  | exact inv_importCSV (by assumption) (by assumption)
  | exact inv_sort (by assumption) (by assumption)
  | exact inv_rename (by assumption) (by assumption)
  | exact inv_deleteSheet (by assumption) (by assumption)
  | exact inv_addObject (by assumption) (by assumption)
  | exact inv_removeObject (by assumption) (by assumption)
  | exact inv_pivot (by assumption) (by assumption)
  | exact inv_refreshPivot (by assumption) (by assumption)
  | exact inv_importFunctions (by assumption) (by assumption))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem p_updateFormulaPick (p : FormulaPick) : Pres (updateFormulaPick p) := by
  unfold updateFormulaPick; pres
local macro_rules | `(tactic| pres_known) => `(tactic| exact p_updateFormulaPick _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem p_startFormulaPick (row col : Nat) (widget : String) (caret : Nat) (selection : Option (Nat × Nat)) : Pres (startFormulaPick row col widget caret selection) := by
  unfold startFormulaPick; pres
local macro_rules | `(tactic| pres_known) => `(tactic| exact p_startFormulaPick _ _ _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem p_extendFormulaPick (row col : Nat) : Pres (extendFormulaPick row col) := by
  unfold extendFormulaPick; pres
local macro_rules | `(tactic| pres_known) => `(tactic| exact p_extendFormulaPick _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem p_showObjects  : Pres (showObjects ) := by
  unfold showObjects; pres
local macro_rules | `(tactic| pres_known) => `(tactic| exact p_showObjects)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem p_beginCellEdit (replacement : Option String) : Pres (beginCellEdit replacement) := by
  unfold beginCellEdit; pres
local macro_rules | `(tactic| pres_known) => `(tactic| exact p_beginCellEdit _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem p_restoreWindowSize  : Pres (restoreWindowSize ) := by
  unfold restoreWindowSize; pres
local macro_rules | `(tactic| pres_known) => `(tactic| exact p_restoreWindowSize)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem p_rememberWindowSize  : Pres (rememberWindowSize ) := by
  unfold rememberWindowSize; pres
local macro_rules | `(tactic| pres_known) => `(tactic| exact p_rememberWindowSize)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem p_returnHome  : Pres (returnHome ) := by
  unfold returnHome; pres
local macro_rules | `(tactic| pres_known) => `(tactic| exact p_returnHome)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem p_commit  : Pres (commit ) := by
  unfold commit; repeat pres_step2
local macro_rules | `(tactic| pres_known) => `(tactic| exact p_commit)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem p_saveFile (saveAs : Bool) : Pres (saveFile saveAs) := by
  unfold saveFile; pres
local macro_rules | `(tactic| pres_known) => `(tactic| exact p_saveFile _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem p_mayDiscard  : Pres (mayDiscard ) := by
  unfold mayDiscard; pres
local macro_rules | `(tactic| pres_known) => `(tactic| exact p_mayDiscard)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem p_selectWhole (kind : String) : Pres (selectWhole kind) := by
  unfold selectWhole; pres
local macro_rules | `(tactic| pres_known) => `(tactic| exact p_selectWhole _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem p_goToSheet (index : Nat) : Pres (goToSheet index) := by
  unfold goToSheet; pres
local macro_rules | `(tactic| pres_known) => `(tactic| exact p_goToSheet _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem p_switchSheet (next : Bool) : Pres (switchSheet next) := by
  unfold switchSheet; pres
local macro_rules | `(tactic| pres_known) => `(tactic| exact p_switchSheet _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem p_columnWidth (auto : Bool) (column : Option Nat) (requested : Nat) : Pres (columnWidth auto column requested) := by
  unfold columnWidth; pres
local macro_rules | `(tactic| pres_known) => `(tactic| exact p_columnWidth _ _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem p_alignOrWidth (kind requested : String) : Pres (alignOrWidth kind requested) := by
  unfold alignOrWidth; pres
local macro_rules | `(tactic| pres_known) => `(tactic| exact p_alignOrWidth _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem p_findCommand (kind : String) (supplied : Option String) : Pres (findCommand kind supplied) := by
  unfold findCommand; pres
local macro_rules | `(tactic| pres_known) => `(tactic| exact p_findCommand _ _)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem p_copyOrCut (cut : Bool) : Pres (copyOrCut cut) := by
  unfold copyOrCut; pres
local macro_rules | `(tactic| pres_known) => `(tactic| exact p_copyOrCut _)

set_option maxHeartbeats 4000000 in
private theorem p_sheetName_rename (supplied : Option String) : Pres (sheetName true supplied) := by
  unfold sheetName; simp only [↓reduceIte]; pres
local macro_rules | `(tactic| pres_known) => `(tactic| exact p_sheetName_rename _)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
private theorem p_applyCommand (c : _root_.Command) (h : ¬ LeanCalcSpec.NotCoveredByValidityPromise c) :
    Pres (applyCommand c) := by
  cases c <;>
    first
    | (exfalso; exact h trivial)
    | (simp only [applyCommand]; pres; done)
    | (unfold applyCommand; pres; done)

theorem checked_commands_keep_the_workbook_valid : LeanCalcSpec.checked_commands_keep_the_workbook_valid := by
  unfold LeanCalcSpec.checked_commands_keep_the_workbook_valid
  intro state command answers covered valid
  have kept := p_applyCommand command covered state.workbook
    {state := {state with pending := none}, answers := answers} rfl valid
  unfold advance
  have same : (applyCommand command).run {state := {state with pending := none}, answers := answers} =
      applyCommand command {state := {state with pending := none}, answers := answers} := rfl
  rw [same]
  cases run : applyCommand command {state := {state with pending := none}, answers := answers} with
  | ok r => rw [run] at kept; exact kept
  | error halt => cases halt <;> exact valid

end LeanCalcProofs
