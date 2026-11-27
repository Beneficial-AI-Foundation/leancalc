import SPEC.LeanCalcSpec
import Std.Data.TreeMap.Lemmas
import Init.Data.String.Lemmas

/- Kernel-checked properties of production LeanCalc definitions.
   These do not certify native code, the OS, or all spreadsheet features. -/
set_option linter.unusedSimpArgs false
namespace LeanCalcProofs
open LeanCalcSpec

-- Storage and bounds.
theorem blank_read : LeanCalcSpec.blank_read := by
  unfold LeanCalcSpec.blank_read
  intro size i
  simp [Sheet.blank, Sheet.get]

theorem write_size : LeanCalcSpec.write_size := by
  unfold LeanCalcSpec.write_size
  intro s i v
  unfold Sheet.setIfInBounds
  split <;> simp only

theorem write_outside : LeanCalcSpec.write_outside := by
  unfold LeanCalcSpec.write_outside
  intro s i v h
  simp [Sheet.setIfInBounds, h]

theorem read_write : LeanCalcSpec.read_write := by
  unfold LeanCalcSpec.read_write
  intro s i v h
  simp [Sheet.setIfInBounds, Nat.not_le.mpr h, Sheet.get]
  split <;> simp_all

theorem read_other : LeanCalcSpec.read_other := by
  unfold LeanCalcSpec.read_other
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

theorem extract_bounded : LeanCalcSpec.extract_bounded := by
  unfold LeanCalcSpec.extract_bounded
  intro s first last
  simp only [extract_size]
  omega

theorem extract_reversed : LeanCalcSpec.extract_reversed := by
  unfold LeanCalcSpec.extract_reversed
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

theorem navigation_bounded : LeanCalcSpec.navigation_bounded := by
  unfold LeanCalcSpec.navigation_bounded
  intro i size direction hi hrows
  unfold moveCell
  split <;> first | (split <;> omega) | omega

-- Evaluation limits and terminal values.
theorem tick_zero : LeanCalcSpec.tick_zero := by
  unfold LeanCalcSpec.tick_zero
  rfl

theorem tick_succ : LeanCalcSpec.tick_succ := by
  unfold LeanCalcSpec.tick_succ
  intro budget
  rfl

theorem eval_depth_zero : LeanCalcSpec.eval_depth_zero := by
  unfold LeanCalcSpec.eval_depth_zero
  intro b seen si i budget
  rfl

theorem expr_depth_zero : LeanCalcSpec.expr_depth_zero := by
  unfold LeanCalcSpec.expr_depth_zero
  intro b seen si budget e
  rfl

theorem expr_budget_zero : LeanCalcSpec.expr_budget_zero := by
  unfold LeanCalcSpec.expr_budget_zero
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
theorem exact_evaluation : LeanCalcSpec.exact_evaluation := by
  unfold LeanCalcSpec.exact_evaluation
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
theorem exact_workbook_noninterference : LeanCalcSpec.exact_workbook_noninterference := by
  unfold LeanCalcSpec.exact_workbook_noninterference
  intro e q depth cost h b₁ b₂ seen₁ seen₂ si₁ si₂ fuel budget hf hb
  rw [exact_evaluation h b₁ seen₁ si₁ fuel budget hf hb,
      exact_evaluation h b₂ seen₂ si₂ fuel budget hf hb]

/-- The actual IO adapter is pure on a successful exact evaluation.
This is not a theorem about rendering, clipboard, or the whole event handler. -/
theorem exact_io_no_effects : LeanCalcSpec.exact_io_no_effects := by
  unfold LeanCalcSpec.exact_io_no_effects
  intro e q depth cost h b seen si fuel budget hf hb
  have he := exact_evaluation h b seen si fuel budget hf hb
  change Phase2.evalExpr fuel b seen si e budget = _ at he
  unfold StateT.run'
  rw [he]
  rfl

-- IF is lazy: the other branch may be any expression, including an error.
theorem if_zero_lazy : LeanCalcSpec.if_zero_lazy := by
  unfold LeanCalcSpec.if_zero_lazy
  intro fuel n k b seen si condition yes no h
  rw [Phase2.evalExpr]
  simp [tick_succ, h, Phase2.number]

theorem if_nonzero_lazy : LeanCalcSpec.if_nonzero_lazy := by
  unfold LeanCalcSpec.if_nonzero_lazy
  intro fuel n k b seen si condition yes no q hq h
  rw [Phase2.evalExpr]
  simp [tick_succ, h, hq, Phase2.number]

theorem division_by_zero : LeanCalcSpec.division_by_zero := by
  unfold LeanCalcSpec.division_by_zero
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
theorem undo_empty : LeanCalcSpec.undo_empty := by
  unfold LeanCalcSpec.undo_empty
  intro m h
  simp [Phase2.undoModel, h]

theorem redo_empty : LeanCalcSpec.redo_empty := by
  unfold LeanCalcSpec.redo_empty
  intro m h
  simp [Phase2.redoModel, h]

theorem undo_then_redo_snapshot : LeanCalcSpec.undo_then_redo_snapshot := by
  unfold LeanCalcSpec.undo_then_redo_snapshot
  intro m s rest h
  simp [Phase2.undoModel, Phase2.redoModel, h]

theorem redo_then_undo_snapshot : LeanCalcSpec.redo_then_undo_snapshot := by
  unfold LeanCalcSpec.redo_then_undo_snapshot
  intro m s rest h
  simp [Phase2.undoModel, Phase2.redoModel, h]

theorem changed_edit_clears_redo : LeanCalcSpec.changed_edit_clears_redo := by
  unfold LeanCalcSpec.changed_edit_clears_redo
  intro m b active h
  simp [Phase2.updateBook, h]

theorem changed_edit_history_bound : LeanCalcSpec.changed_edit_history_bound := by
  unfold LeanCalcSpec.changed_edit_history_bound
  intro m b active h
  simp [Phase2.updateBook, h]
  omega


-- Proof-only relationships between implementation folds and the SPEC definitions.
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

theorem absolute_value : LeanCalcSpec.absolute_value := by
  unfold LeanCalcSpec.absolute_value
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

theorem int_floor : LeanCalcSpec.int_floor := by
  unfold LeanCalcSpec.int_floor
  intro q
  simp [MathFunctions.apply]

theorem mod_value : LeanCalcSpec.mod_value := by
  unfold LeanCalcSpec.mod_value
  intro x y hy
  simp [MathFunctions.apply, hy]

theorem mod_zero_error : LeanCalcSpec.mod_zero_error := by
  unfold LeanCalcSpec.mod_zero_error
  intro x
  simp [MathFunctions.apply]

theorem quotient_value : LeanCalcSpec.quotient_value := by
  unfold LeanCalcSpec.quotient_value
  intro x y hy
  simp [MathFunctions.apply, hy]

theorem quotient_zero_error : LeanCalcSpec.quotient_zero_error := by
  unfold LeanCalcSpec.quotient_zero_error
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

theorem cancel_prompt_no_effects : LeanCalcSpec.cancel_prompt_no_effects := by
  unfold LeanCalcSpec.cancel_prompt_no_effects
  intro answer hy hn
  simp [discardDecision, hy]
  rw [show (answer == "no") = false from beq_eq_false_iff_ne.mpr hn]

theorem discard_prompt_no_save : LeanCalcSpec.discard_prompt_no_save := by
  unfold LeanCalcSpec.discard_prompt_no_save
  rfl


theorem abs_matches_rational_abs : LeanCalcSpec.abs_matches_rational_abs := by
  unfold LeanCalcSpec.abs_matches_rational_abs
  intro q
  unfold MathFunctions.absQ
  split
  · exact (Rat.abs_of_nonpos (Rat.le_of_lt ‹q < 0›)).symm
  · exact (Rat.abs_of_nonneg (Rat.not_lt.mp ‹¬q < 0›)).symm

theorem abs_nonnegative : LeanCalcSpec.abs_nonnegative := by
  unfold LeanCalcSpec.abs_nonnegative
  intro q
  rw [abs_matches_rational_abs]
  exact Rat.abs_nonneg

theorem abs_negation_invariant : LeanCalcSpec.abs_negation_invariant := by
  unfold LeanCalcSpec.abs_negation_invariant
  intro q
  simp [abs_matches_rational_abs]

theorem abs_wrong_arity : LeanCalcSpec.abs_wrong_arity := by
  unfold LeanCalcSpec.abs_wrong_arity
  intro xs h
  simp [MathFunctions.apply, h]

theorem mod_wrong_arity : LeanCalcSpec.mod_wrong_arity := by
  unfold LeanCalcSpec.mod_wrong_arity
  intro xs h
  simp [MathFunctions.apply, h]

theorem round_digit_limit : LeanCalcSpec.round_digit_limit := by
  unfold LeanCalcSpec.round_digit_limit
  intro x digits h
  simp [MathFunctions.apply, h]

theorem factorial_domain : LeanCalcSpec.factorial_domain := by
  unfold LeanCalcSpec.factorial_domain
  intro x h
  simp [MathFunctions.apply, h]

theorem logarithm_domain : LeanCalcSpec.logarithm_domain := by
  unfold LeanCalcSpec.logarithm_domain
  intro x base h
  rcases h with h | h | h <;> simp [MathFunctions.apply, h]

theorem power_zero_negative : LeanCalcSpec.power_zero_negative := by
  unfold LeanCalcSpec.power_zero_negative
  intro y h
  simp [MathFunctions.power, h]

-- A visible error is returned before attempting to read an invalid cell.
theorem eval_invalid_sheet : LeanCalcSpec.eval_invalid_sheet := by
  unfold LeanCalcSpec.eval_invalid_sheet
  intro fuel budget si i b seen h
  rw [Phase2.eval]
  simp [tick_succ, h]

theorem eval_invalid_cell : LeanCalcSpec.eval_invalid_cell := by
  unfold LeanCalcSpec.eval_invalid_cell
  intro fuel budget si i b seen h
  rw [Phase2.eval]
  simp [tick_succ, h]

theorem eval_cycle : LeanCalcSpec.eval_cycle := by
  unfold LeanCalcSpec.eval_cycle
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

theorem variance_alias : LeanCalcSpec.variance_alias := by
  unfold LeanCalcSpec.variance_alias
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

theorem iferror_success : LeanCalcSpec.iferror_success := by
  unfold LeanCalcSpec.iferror_success
  intro fuel n k b seen si a fallback v h
  rw [Phase2.evalExpr]
  simp [tick_succ, h]

theorem iferror_failure : LeanCalcSpec.iferror_failure := by
  unfold LeanCalcSpec.iferror_failure
  intro fuel n b seen si a fallback error h
  rw [Phase2.evalExpr]
  simp [tick_succ, h]


/-- UTF-8 adds no loss to any serialized native document, including Unicode. -/
theorem native_utf8_roundtrip : LeanCalcSpec.native_utf8_roundtrip := by
  unfold LeanCalcSpec.native_utf8_roundtrip
  intro text
  simp [String.fromUTF8?, String.isValidUTF8, String.fromUTF8]

theorem native_invalid_utf8_rejected : LeanCalcSpec.native_invalid_utf8_rejected := by
  unfold LeanCalcSpec.native_invalid_utf8_rejected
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

theorem native_rejects_decode_failure : LeanCalcSpec.native_rejects_decode_failure := by
  unfold LeanCalcSpec.native_rejects_decode_failure
  intro book active message h
  unfold NativePersistence.encodeChecked
  dsimp only
  rw [h]

theorem native_rejects_information_loss : LeanCalcSpec.native_rejects_information_loss := by
  unfold LeanCalcSpec.native_rejects_information_loss
  intro book restored active tab h different
  unfold NativePersistence.encodeChecked
  dsimp only
  rw [h]
  dsimp only
  simp only [ite_eq_right different]

/-- The physical file may be read from another location; only its unchanged
    bytes matter here. Filesystem durability and concurrent writers are outside
    this pure decoding theorem. -/
theorem native_reload_identical_bytes : LeanCalcSpec.native_reload_identical_bytes := by
  unfold LeanCalcSpec.native_reload_identical_bytes
  intro book active written readBack saved disk
  subst readBack
  exact native_accepted_roundtrip book active written saved

/-- The actual native byte producer passes through the checked serializer. -/
theorem native_bytes_use_checked_serializer : LeanCalcSpec.native_bytes_use_checked_serializer := by
  unfold LeanCalcSpec.native_bytes_use_checked_serializer
  intro m delimiter created path ext
  simp [FileFormats.bytes, ext]

/-- The real calculation adapter only returns a value or an IO error. Neither
    branch invokes an IO primitive. Native externs and rendering are excluded. -/
theorem calculation_adapter_is_effect_free : LeanCalcSpec.calculation_adapter_is_effect_free := by
  unfold LeanCalcSpec.calculation_adapter_is_effect_free
  intro book sheet cell
  cases Phase2.cellValue book sheet cell <;> rfl

theorem native_read_success_is_pure : LeanCalcSpec.native_read_success_is_pure := by
  unfold LeanCalcSpec.native_read_success_is_pure
  intro path bytes book active ext decoded
  simp [FileFormats.read, FileFormats.readable, ext, decoded, IO.ofExcept]
  rfl

theorem native_read_error_is_effect_free : LeanCalcSpec.native_read_error_is_effect_free := by
  unfold LeanCalcSpec.native_read_error_is_effect_free
  intro path bytes message ext decoded
  simp [FileFormats.read, FileFormats.readable, ext, decoded, IO.ofExcept]
  rfl

/-- Failure at the real serializer boundary cannot reach the disk check or write. -/
theorem native_encoding_failure_no_write : LeanCalcSpec.native_encoding_failure_no_write := by
  unfold LeanCalcSpec.native_encoding_failure_no_write
  intro m path message expected delimiter ours ext failed
  unfold encodeThenSave
  rw [native_bytes_use_checked_serializer m delimiter ours path ext, failed]
  rfl

/-- The public read path, not just an isolated decoder, recovers accepted bytes. -/
theorem native_public_read_roundtrip : LeanCalcSpec.native_public_read_roundtrip := by
  unfold LeanCalcSpec.native_public_read_roundtrip
  intro book active bytes path ext accepted
  obtain ⟨restored,tab,decoded,same⟩ := native_accepted_roundtrip book active bytes accepted
  exact ⟨restored,tab,native_read_success_is_pure path bytes restored tab ext decoded,same⟩



end LeanCalcProofs
