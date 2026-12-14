import re, pathlib, sys
ROOT = pathlib.Path(__file__).resolve().parents[2] / 'SRC/LEAN/CODE'
def defs():
    out = []
    for file, ns in [('Engine.lean', ''), ('FileFormats.lean', 'FileFormats.'), ('View.lean', ''), ('Command.lean', '')]:
        text = (ROOT / file).read_text()
        for m in re.finditer(r'^def (\w+)((?:\s*[\(\{][^\n]*?[\)\}])*)\s*:\s*Engine [^\n]*?:=', text, re.M):
            name, binders = m.group(1), ' '.join(m.group(2).split())
            if file == 'Engine.lean' and name in ('fail', 'tell', 'ask', 'get', 'set', 'modify', 'unwrap'):
                continue
            if name == 'applyCommand':
                continue
            binders = re.sub(r'\s*:=\s*[^()]*\)', ')', binders)       # drop default values
            binders = re.sub(r'\{α : Type\}', '', binders).strip()
            args = []
            for group in re.findall(r'\(([^():]+):', binders):
                args += group.split()
            out.append((ns + name, binders, args))
    return out
if __name__ == '__main__':
    for d in defs(): print(d)

CORE = r'''
namespace Quiet
variable {banned : Effect → Prop} {α β : Type}

theorem pure (a : α) : Quiet banned (Pure.pure a : Engine α) := fun _ h => h

theorem bind {x : Engine α} {f : α → Engine β} (hx : Quiet banned x) (hf : ∀ a, Quiet banned (f a)) :
    Quiet banned (x >>= f) := by
  intro turn h
  have h1 := hx turn h
  have key : (x >>= f) turn = (x turn >>= fun p => f p.1 p.2) := rfl
  rw [key]
  cases hxt : x turn with
  | error e => rw [hxt] at h1; cases e <;> exact h1
  | ok r => rw [hxt] at h1; exact hf r.1 r.2 h1

theorem fail (message : String) : Quiet banned (Engine.fail message : Engine α) := fun _ _ => trivial

theorem tell {e : Effect} (ok : ¬ banned e) : Quiet banned (Engine.tell e) := by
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

theorem ask {e : Effect} (ok : ¬ banned e) : Quiet banned (Engine.ask e) := by
  intro turn h
  unfold Engine.ask
  cases turn.answers[turn.used]? with
  | none => exact ⟨h, ok⟩
  | some a => simp

theorem get (field : Field α) : Quiet banned field.get := fun _ h => h
theorem set (field : Field α) (v : α) : Quiet banned (field.set v) := fun _ h => h
theorem modify (field : Field α) (f : α → α) : Quiet banned (field.modify f) := fun _ h => h
theorem unwrap (v : Except String α) : Quiet banned (_root_.unwrap v) := by
  cases v with
  | ok a => exact pure a
  | error e => exact fail e
theorem asText (a : Answer) : Quiet banned a.asText := by
  cases a <;> first | exact pure _ | exact fail _

theorem forInList {σ γ : Type} (l : List γ) (init : σ) (f : γ → σ → Engine (ForInStep σ))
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
theorem forInRange {σ : Type} (r : Std.Legacy.Range) (init : σ) (f : Nat → σ → Engine (ForInStep σ))
    (hf : ∀ a s, Quiet banned (f a s)) : Quiet banned (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact forInList _ _ _ hf
theorem forInArray {σ γ : Type} (xs : Array γ) (init : σ) (f : γ → σ → Engine (ForInStep σ))
    (hf : ∀ a s, Quiet banned (f a s)) : Quiet banned (forIn xs init f) := by
  rw [← Array.forIn_toList]; exact forInList _ _ _ hf
theorem discard {x : Engine α} (h : Quiet banned x) : Quiet banned (discard x) :=
  bind h (fun _ => pure _)
theorem map {x : Engine α} (g : α → β) (h : Quiet banned x) : Quiet banned (g <$> x) := by
  have : g <$> x = x >>= fun a => Pure.pure (g a) := rfl
  rw [this]; exact bind h (fun _ => pure _)
theorem tryCatch {x : Engine α} {handler : String → Engine α} (hx : Quiet banned x)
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
'''

def lemmas(banned, skip=(), prefix='q_'):
    lines = []
    for name, binders, args in defs():
        if name in skip:
            continue
        q = prefix + name.replace('.', '_')
        binders = binders.replace('(m : Model)', '(m : Phase2.Model)')
        lines.append(f'set_option maxHeartbeats 4000000 in\nset_option maxRecDepth 100000 in\ntheorem {q} {binders} : Quiet {banned} ({name} {" ".join(args)}) := by\n  unfold {name}; quiet')
        lines.append(f'macro_rules | `(tactic| quiet_known) => `(tactic| exact {q}{" _" * len(args)})')
    return '\n'.join(lines) + '\n'

KCORE = r'''
namespace Keeps
variable {β : Type} {proj : State → β} {α γ : Type}

theorem pure (a : α) : Keeps proj (Pure.pure a : Engine α) := fun _ => rfl

theorem bind {x : Engine α} {f : α → Engine γ} (hx : Keeps proj x) (hf : ∀ a, Keeps proj (f a)) :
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

theorem fail (message : String) : Keeps proj (Engine.fail message : Engine α) := fun _ => trivial

theorem tell (e : Effect) : Keeps proj (Engine.tell e) := by
  intro turn
  have key : Engine.tell e turn = .ok ((), if turn.used < turn.answers.size then turn else {turn with told := turn.told.push e}) := rfl
  rw [key]
  show proj (if turn.used < turn.answers.size then turn else {turn with told := turn.told.push e}).state = proj turn.state
  split <;> rfl

theorem ask (e : Effect) : Keeps proj (Engine.ask e) := by
  intro turn
  unfold Engine.ask
  cases turn.answers[turn.used]? with
  | none => trivial
  | some a => rfl

theorem get (field : Field α) : Keeps proj field.get := fun _ => rfl
theorem set (field : Field α) (v : α) (same : ∀ s, proj (field.write v s) = proj s) :
    Keeps proj (field.set v) := fun turn => same turn.state
theorem modify (field : Field α) (f : α → α) (same : ∀ v s, proj (field.write v s) = proj s) :
    Keeps proj (field.modify f) := fun turn => same _ turn.state
theorem unwrap (v : Except String α) : Keeps proj (_root_.unwrap v) := by
  cases v with
  | ok a => exact pure a
  | error e => exact fail e
theorem asText (a : Answer) : Keeps proj a.asText := by
  cases a <;> first | exact pure _ | exact fail _

theorem forInList {σ δ : Type} (l : List δ) (init : σ) (f : δ → σ → Engine (ForInStep σ))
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
theorem forInRange {σ : Type} (r : Std.Legacy.Range) (init : σ) (f : Nat → σ → Engine (ForInStep σ))
    (hf : ∀ a s, Keeps proj (f a s)) : Keeps proj (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact forInList _ _ _ hf
theorem forInArray {σ δ : Type} (xs : Array δ) (init : σ) (f : δ → σ → Engine (ForInStep σ))
    (hf : ∀ a s, Keeps proj (f a s)) : Keeps proj (forIn xs init f) := by
  rw [← Array.forIn_toList]; exact forInList _ _ _ hf
theorem discard {x : Engine α} (h : Keeps proj x) : Keeps proj (discard x) :=
  bind h (fun _ => pure _)
theorem map {x : Engine α} (g : α → γ) (h : Keeps proj x) : Keeps proj (g <$> x) := by
  have : g <$> x = x >>= fun a => Pure.pure (g a) := rfl
  rw [this]; exact bind h (fun _ => pure _)
theorem tryCatch {x : Engine α} {handler : String → Engine α} (hx : Keeps proj x)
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

syntax "keeps_known" : tactic
macro_rules | `(tactic| keeps_known) => `(tactic| assumption)
macro "keeps_step" : tactic => `(tactic| first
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
macro "keeps" : tactic => `(tactic| repeat keeps_step)
'''

def keeps_lemmas(proj, skip=(), prefix='k_'):
    lines = []
    for name, binders, args in defs():
        if name in skip:
            continue
        q = prefix + name.replace('.', '_')
        binders = binders.replace('(m : Model)', '(m : Phase2.Model)')
        lines.append(f'set_option maxHeartbeats 4000000 in\nset_option maxRecDepth 100000 in\ntheorem {q} {binders} : Keeps {proj} ({name} {" ".join(args)}) := by\n  unfold {name}; keeps')
        lines.append(f'macro_rules | `(tactic| keeps_known) => `(tactic| exact {q}{" _" * len(args)})')
    return '\n'.join(lines) + '\n'

TCORE = r'''
theorem Chain.trans {a b c : Phase2.Model} (h1 : Chain a b) (h2 : Chain b c) : Chain a c := by
  induction h2 with
  | refl => exact h1
  | tail _ step ih => exact .tail ih step

namespace TracksFrom
variable {α γ : Type} {m : Phase2.Model}

theorem ofKeeps {x : Engine α} (h : Keeps workbookOf x) : TracksFrom m x := by
  intro turn hm
  have h1 := h turn
  cases hxt : x turn with
  | error e => trivial
  | ok r =>
    rw [hxt] at h1
    have e : r.2.state.workbook = m := h1.trans hm
    show Chain m r.2.state.workbook
    rw [e]; exact .refl _

theorem bindAll {x : Engine α} {f : α → Engine γ} (hx : Tracks x) (hf : ∀ a, Tracks (f a)) :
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
    show match f r.1 r.2 with | .ok (_, after) => Chain m after.state.workbook | .error _ => True
    cases hft : f r.1 r.2 with
    | error e => trivial
    | ok r2 => rw [hft] at h2; exact Chain.trans h1 h2

theorem bindKeep {x : Engine α} {f : α → Engine γ} (hx : Keeps workbookOf x) (hf : ∀ a, TracksFrom m (f a)) :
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

theorem bindGet {f : Phase2.Model → Engine γ} (hf : TracksFrom m (f m)) :
    TracksFrom m (model.get >>= f) := by
  intro turn hm
  have h := hf turn hm
  have key : (model.get >>= f) turn = f turn.state.workbook turn := rfl
  rw [key, hm]; exact h

theorem bindSet {v : Phase2.Model} {f : Unit → Engine γ} (step : Step m v) (hf : TracksFrom v (f ())) :
    TracksFrom m (model.set v >>= f) := by
  intro turn hm
  have h := hf {turn with state := {turn.state with workbook := v}} rfl
  have key : (model.set v >>= f) turn = f () {turn with state := {turn.state with workbook := v}} := rfl
  rw [key]
  cases hft : f () {turn with state := {turn.state with workbook := v}} with
  | error e => trivial
  | ok r => rw [hft] at h; exact Chain.trans (.tail (.refl _) step) h

theorem set {v : Phase2.Model} (step : Step m v) : TracksFrom m (model.set v) := by
  intro turn hm
  exact .tail (.refl _) step

theorem bindModify {g : Phase2.Model → Phase2.Model} {f : Unit → Engine γ} (step : Step m (g m))
    (hf : TracksFrom (g m) (f ())) : TracksFrom m (model.modify g >>= f) := by
  intro turn hm
  have h := hf {turn with state := {turn.state with workbook := g m}} rfl
  have key : (model.modify g >>= f) turn = f () {turn with state := {turn.state with workbook := g turn.state.workbook}} := rfl
  rw [key, hm]
  cases hft : f () {turn with state := {turn.state with workbook := g m}} with
  | error e => trivial
  | ok r => rw [hft] at h; exact Chain.trans (.tail (.refl _) step) h

theorem bindUnwrap {e : Except String α} {f : α → Engine γ} (hf : ∀ v, e = .ok v → TracksFrom m (f v)) :
    TracksFrom m (unwrap e >>= f) := by
  cases e with
  | error msg => intro turn _; trivial
  | ok v => exact hf v rfl

theorem tryCatch {x : Engine α} {handler : String → Engine α} (hx : TracksFrom m x)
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

theorem Tracks.apply {α : Type} {x : Engine α} {m : Phase2.Model} (h : Tracks x) : TracksFrom m x := h m
theorem Tracks.mk {α : Type} {x : Engine α} (h : ∀ m, TracksFrom m x) : Tracks x := h
theorem Tracks.pure {α : Type} (a : α) : Tracks (Pure.pure a : Engine α) := fun _ => TracksFrom.ofKeeps (Keeps.pure a)
theorem TracksFrom.discard {α : Type} {x : Engine α} {m : Phase2.Model} (h : Tracks x) : TracksFrom m (discard x) :=
  TracksFrom.bindAll h (fun _ => Tracks.pure _)
theorem Tracks.forInList {σ δ : Type} (l : List δ) (init : σ) (f : δ → σ → Engine (ForInStep σ))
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
theorem Tracks.forInRange {σ : Type} (r : Std.Legacy.Range) (init : σ) (f : Nat → σ → Engine (ForInStep σ))
    (hf : ∀ a s, Tracks (f a s)) : Tracks (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact Tracks.forInList _ _ _ hf
theorem Tracks.forInArray {σ δ : Type} (xs : Array δ) (init : σ) (f : δ → σ → Engine (ForInStep σ))
    (hf : ∀ a s, Tracks (f a s)) : Tracks (forIn xs init f) := by
  rw [← Array.forIn_toList]; exact Tracks.forInList _ _ _ hf

syntax "tracks_known" : tactic
macro_rules | `(tactic| tracks_known) => `(tactic| assumption)
syntax "step_goal" : tactic
macro "tracks_step" : tactic => `(tactic| first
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
macro "tracks" : tactic => `(tactic| repeat tracks_step)
'''

def tracks_lemmas(change, skip=()):
    lines = []
    for name, binders, args in defs():
        if name in skip:
            continue
        binders = binders.replace('(m : Model)', '(m : Phase2.Model)')
        opts = 'set_option maxHeartbeats 4000000 in\nset_option maxRecDepth 100000 in\n'
        if name in change:
            q = 't_' + name.replace('.', '_')
            lines.append(f'{opts}theorem {q} {binders} : Tracks ({name} {" ".join(args)}) := by\n  unfold {name}; tracks')
            lines.append(f'macro_rules | `(tactic| tracks_known) => `(tactic| exact {q}{" _" * len(args)})')
        else:
            q = 'w_' + name.replace('.', '_')
            lines.append(f'{opts}theorem {q} {binders} : Keeps workbookOf ({name} {" ".join(args)}) := by\n  unfold {name}; keeps')
            lines.append(f'macro_rules | `(tactic| keeps_known) => `(tactic| exact {q}{" _" * len(args)})')
    return '\n'.join(lines) + '\n'

PCORE = r'''
namespace PresFrom
variable {α γ : Type} {m : Phase2.Model}

theorem ofKeeps {x : Engine α} (h : Keeps workbookOf x) : PresFrom m x := by
  intro turn hm inv
  have h1 := h turn
  cases hxt : x turn with
  | error e => trivial
  | ok r =>
    rw [hxt] at h1
    have e : r.2.state.workbook = m := h1.trans hm
    show Sound r.2.state.workbook
    rw [e]; exact inv

theorem bindAll {x : Engine α} {f : α → Engine γ} (hx : Pres x) (hf : ∀ a, Pres (f a)) :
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

theorem bindKeep {x : Engine α} {f : α → Engine γ} (hx : Keeps workbookOf x) (hf : ∀ a, PresFrom m (f a)) :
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

theorem bindGet {f : Phase2.Model → Engine γ} (hf : PresFrom m (f m)) :
    PresFrom m (model.get >>= f) := by
  intro turn hm inv
  have h := hf turn hm inv
  have key : (model.get >>= f) turn = f turn.state.workbook turn := rfl
  rw [key, hm]; exact h

theorem bindSet {v : Phase2.Model} {f : Unit → Engine γ} (step : Sound m → Sound v) (hf : PresFrom v (f ())) :
    PresFrom m (model.set v >>= f) := by
  intro turn hm inv
  exact hf {turn with state := {turn.state with workbook := v}} rfl (step inv)

theorem set {v : Phase2.Model} (step : Sound m → Sound v) : PresFrom m (model.set v) := by
  intro turn hm inv
  exact step inv

theorem bindModify {g : Phase2.Model → Phase2.Model} {f : Unit → Engine γ} (step : Sound m → Sound (g m))
    (hf : PresFrom (g m) (f ())) : PresFrom m (model.modify g >>= f) := by
  intro turn hm inv
  have h := hf {turn with state := {turn.state with workbook := g m}} rfl (step inv)
  have key : (model.modify g >>= f) turn = f () {turn with state := {turn.state with workbook := g turn.state.workbook}} := rfl
  rw [key, hm]; exact h

theorem bindUnwrap {e : Except String α} {f : α → Engine γ} (hf : ∀ v, e = .ok v → PresFrom m (f v)) :
    PresFrom m (unwrap e >>= f) := by
  cases e with
  | error msg => intro turn _ _; trivial
  | ok v => exact hf v rfl

theorem bindChecked {e : Except String α} {f : Unit → Engine γ} (hf : ∀ v, e = .ok v → PresFrom m (f ())) :
    PresFrom m (discard (unwrap e) >>= f) := by
  cases e with
  | error msg => intro turn _ _; trivial
  | ok v => exact hf v rfl

theorem tryCatch {x : Engine α} {handler : String → Engine α} (hx : PresFrom m x)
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

theorem bindPure {v : α} {f : α → Engine γ} (h : PresFrom m (f v)) : PresFrom m (Pure.pure v >>= f) := h
end PresFrom

theorem Pres.apply {α : Type} {x : Engine α} {m : Phase2.Model} (h : Pres x) : PresFrom m x := h m
theorem Pres.mk {α : Type} {x : Engine α} (h : ∀ m, PresFrom m x) : Pres x := h
theorem Pres.pure {α : Type} (a : α) : Pres (Pure.pure a : Engine α) := fun _ => PresFrom.ofKeeps (Keeps.pure a)
theorem PresFrom.discard {α : Type} {x : Engine α} {m : Phase2.Model} (h : Pres x) : PresFrom m (discard x) :=
  PresFrom.bindAll h (fun _ => Pres.pure _)
theorem Pres.forInList {σ δ : Type} (l : List δ) (init : σ) (f : δ → σ → Engine (ForInStep σ))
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
theorem Pres.forInRange {σ : Type} (r : Std.Legacy.Range) (init : σ) (f : Nat → σ → Engine (ForInStep σ))
    (hf : ∀ a s, Pres (f a s)) : Pres (forIn r init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact Pres.forInList _ _ _ hf
theorem Pres.forInArray {σ δ : Type} (xs : Array δ) (init : σ) (f : δ → σ → Engine (ForInStep σ))
    (hf : ∀ a s, Pres (f a s)) : Pres (forIn xs init f) := by
  rw [← Array.forIn_toList]; exact Pres.forInList _ _ _ hf

syntax "pres_known" : tactic
macro_rules | `(tactic| pres_known) => `(tactic| assumption)
syntax "inv_goal" : tactic
macro "pres_step" : tactic => `(tactic| first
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
macro "pres" : tactic => `(tactic| repeat pres_step)
macro "pres_step2" : tactic => `(tactic| first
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
'''

def pres_lemmas(change, skip=(), with_keeps=False):
    lines = []
    for name, binders, args in defs():
        if name in skip:
            continue
        binders = binders.replace('(m : Model)', '(m : Phase2.Model)')
        opts = 'set_option maxHeartbeats 4000000 in\nset_option maxRecDepth 100000 in\n'
        if name in change:
            q = 'p_' + name.replace('.', '_')
            lines.append(f'{opts}theorem {q} {binders} : Pres ({name} {" ".join(args)}) := by\n  unfold {name}; pres')
            lines.append(f'macro_rules | `(tactic| pres_known) => `(tactic| exact {q}{" _" * len(args)})')
        elif with_keeps:
            q = 'w_' + name.replace('.', '_')
            lines.append(f'{opts}theorem {q} {binders} : Keeps workbookOf ({name} {" ".join(args)}) := by\n  unfold {name}; keeps')
            lines.append(f'macro_rules | `(tactic| keeps_known) => `(tactic| exact {q}{" _" * len(args)})')
    return '\n'.join(lines) + '\n'
