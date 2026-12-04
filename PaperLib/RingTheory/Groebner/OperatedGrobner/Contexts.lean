module

public import PaperLib.RingTheory.Groebner.OperatedGrobner.Words

/-!
# Single-Hole and Two-Hole Contexts and Overlap Classification on Commutative $\Omega$-Words

This module formalizes single-hole contexts $\mathcal{Q}^\star(X)$
(`PaperLib.CommOmega.CommOmegaContext X Ω`) and disjoint two-hole contexts
$\mathcal{Q}^{\star_1, \star_2}(X)$ (`PaperLib.CommOmega.CommOmegaBiContext X Ω`) on the free
commutative $\Omega$-semigroup `PaperLib.CommOmega.CommOmegaWord X Ω` under standard Lean axioms,
together with word substitution, context composition, breadth positivity, and the exhaustive
overlap classification theorem (`PaperLib.CommOmega.overlap_classification`) splitting any
equation $u_1|_{v_1} = u_2|_{v_2}$ into disjoint, intersection, or inclusion cases.

## Main definitions

- `PaperLib.CommOmega.PrimeContext`, `PaperLib.CommOmega.CommOmegaContext`: canonical quotient-free
  inductive representation of single-hole $\star$-$\Omega$-words $\mathcal{Q}^\star(X)$.
- `PaperLib.CommOmega.CommOmegaContext.hole`, `PaperLib.CommOmega.CommOmegaContext.opWrap`,
  `PaperLib.CommOmega.CommOmegaContext.mulLeft`, `PaperLib.CommOmega.CommOmegaContext.mulOpt`,
  `PaperLib.CommOmega.CommOmegaContext.subst`, `PaperLib.CommOmega.CommOmegaContext.comp`:
  constructors, word substitution $u|_s$, and context composition $u_1|_{u_2}$.
- `PaperLib.CommOmega.CommOmegaBiContext`, `PaperLib.CommOmega.CommOmegaBiContext.biSubst`,
  `PaperLib.CommOmega.CommOmegaBiContext.leftHole`,
  `PaperLib.CommOmega.CommOmegaBiContext.rightHole`: disjoint two-hole
  $(\star_1, \star_2)$-$\Omega$-words $\mathcal{Q}^{\star_1, \star_2}(X)$ and partial
  specializations $\Pi|_{\star_1, v_2}$ and $\Pi|_{v_1, \star_2}$.

## Main results

- `PaperLib.CommOmega.CommOmegaContext.subst_comp`,
  `PaperLib.CommOmega.CommOmegaContext.subst_mulLeft`,
  `PaperLib.CommOmega.CommOmegaContext.subst_opWrap`,
  `PaperLib.CommOmega.CommOmegaContext.subst_injective`,
  `PaperLib.CommOmega.CommOmegaContext.bre_subst_pos`: equational laws, injectivity, and breadth
  positivity for context substitution.
- `PaperLib.CommOmega.CommOmegaBiContext.subst_leftHole`,
  `PaperLib.CommOmega.CommOmegaBiContext.subst_rightHole`: compatibility of partial
  specialization with two-hole substitution.
- `PaperLib.CommOmega.overlap_classification`: complete trichotomy for $u_1|_{v_1} = u_2|_{v_2}$
  into disjoint (`PaperLib.CommOmega.CommOmegaBiContext`), intersection ($a v_1 = b v_2$ with
  $\mathrm{bre}(a v_1) < \mathrm{bre}(v_1) + \mathrm{bre}(v_2)$), or inclusion
  ($v_1 = c|_{v_2}$ or $v_2 = c|_{v_1}$).

## References

- Jianjun Qiu, *Gröbner–Shirshov bases for commutative algebras with multiple operators and
  free commutative Rota–Baxter algebras*, Asian-European Journal of Mathematics (2014),
  DOI `10.1142/S1793557114500338`.
- L. A. Bokut, Yuqun Chen, and Jianjun Qiu, *Gröbner–Shirshov bases for associative algebras
  with multiple operators and free Rota–Baxter algebras*, Journal of Pure and Applied Algebra
  (2009), DOI `10.1016/j.jpaa.2009.05.005`.
-/

public section

universe u v

namespace PaperLib.CommOmega

/-! ### 1. Single-hole contexts $\mathcal{Q}^\star(X)$ -/

mutual
  /-- A prime commutative $\Omega$-factor containing a single hole $\star$. -/
  inductive PrimeContext (X : Type u) (Ω : ℕ+ → Type v) : Type (max u v)
    | hole : PrimeContext X Ω
    | op {t : ℕ+} (θ : Ω t) (idx : Fin t)
        (others : {j : Fin t // j ≠ idx} → CommOmegaWord X Ω)
        (inner : CommOmegaContext X Ω) : PrimeContext X Ω

  /-- A single-hole commutative $\star$-$\Omega$-word $u \in \mathcal{Q}^\star(X)$ in canonical
  normal form (either a prime $\star$-factor or a product of a $\mathcal{Q}(X)$-word with a
  prime $\star$-factor). -/
  inductive CommOmegaContext (X : Type u) (Ω : ℕ+ → Type v) : Type (max u v)
    | prime (p : PrimeContext X Ω) : CommOmegaContext X Ω
    | mul (rest : CommOmegaWord X Ω) (p : PrimeContext X Ω) : CommOmegaContext X Ω
end

namespace CommOmegaContext

variable {X : Type u} {Ω : ℕ+ → Type v}

/-- The trivial single-hole context $\star \in \mathcal{Q}^\star(X)$. -/
def hole : CommOmegaContext X Ω := .prime .hole

lemma hole_def : (hole : CommOmegaContext X Ω) = .prime .hole := by rfl

/-- Wrapping a single-hole context in an operator $\theta \in \Omega_t$ at coordinate `idx`. -/
def opWrap {t : ℕ+} (θ : Ω t) (idx : Fin t)
    (others : {j : Fin t // j ≠ idx} → CommOmegaWord X Ω)
    (inner : CommOmegaContext X Ω) : CommOmegaContext X Ω :=
  .prime (.op θ idx others inner)

lemma opWrap_def {t : ℕ+} (θ : Ω t) (idx : Fin t)
    (others : {j : Fin t // j ≠ idx} → CommOmegaWord X Ω)
    (inner : CommOmegaContext X Ω) :
    opWrap θ idx others inner = .prime (.op θ idx others inner) := by rfl

/-- Left multiplication of a single-hole context by a word $a \in \mathcal{Q}(X)$, preserving
canonical normal form. -/
def mulLeft (a : CommOmegaWord X Ω) : CommOmegaContext X Ω → CommOmegaContext X Ω
  | .prime p => .mul a p
  | .mul rest p => .mul (a * rest) p

lemma mulLeft_prime (a : CommOmegaWord X Ω) (p : PrimeContext X Ω) :
    (prime p).mulLeft a = .mul a p := by rfl

lemma mulLeft_mul (a rest : CommOmegaWord X Ω) (p : PrimeContext X Ω) :
    (mul rest p).mulLeft a = .mul (a * rest) p := by rfl

end CommOmegaContext

mutual
  /-- Substitute a commutative $\Omega$-word $s \in \mathcal{Q}(X)$ into a `PrimeContext`. -/
  noncomputable def PrimeContext.subst {X : Type u} {Ω : ℕ+ → Type v} :
      PrimeContext X Ω → CommOmegaWord X Ω → CommOmegaWord X Ω
    | .hole, s => s
    | .op θ idx others inner, s =>
        CommOmegaWord.op θ fun j ↦
          if h : j = idx then inner.subst s else others ⟨j, h⟩

  /-- Substitute a commutative $\Omega$-word $s \in \mathcal{Q}(X)$ for $\star$ in
  $u \in \mathcal{Q}^\star(X)$, yielding $u|_s \in \mathcal{Q}(X)$. -/
  noncomputable def CommOmegaContext.subst {X : Type u} {Ω : ℕ+ → Type v} :
      CommOmegaContext X Ω → CommOmegaWord X Ω → CommOmegaWord X Ω
    | .prime p, s => p.subst s
    | .mul rest p, s => rest * p.subst s
end

namespace CommOmegaContext

variable {X : Type u} {Ω : ℕ+ → Type v}

@[simp] lemma subst_hole (s : CommOmegaWord X Ω) :
    (hole (X := X) (Ω := Ω)).subst s = s := by rfl

@[simp] lemma subst_prime_hole (s : CommOmegaWord X Ω) :
    (CommOmegaContext.prime (PrimeContext.hole (X := X) (Ω := Ω))).subst s = s := by rfl

@[simp] lemma subst_mul_hole (rest s : CommOmegaWord X Ω) :
    (CommOmegaContext.mul rest .hole).subst s = rest * s := by rfl

@[simp] lemma subst_opWrap {t : ℕ+} (θ : Ω t) (idx : Fin t)
    (others : {j : Fin t // j ≠ idx} → CommOmegaWord X Ω)
    (inner : CommOmegaContext X Ω) (s : CommOmegaWord X Ω) :
    (opWrap θ idx others inner).subst s =
      CommOmegaWord.op θ (fun j ↦ if h : j = idx then inner.subst s else others ⟨j, h⟩) := by rfl

@[simp] lemma subst_mul_op (rest : CommOmegaWord X Ω) {t : ℕ+} (θ : Ω t) (idx : Fin t)
    (others : {j : Fin t // j ≠ idx} → CommOmegaWord X Ω)
    (inner : CommOmegaContext X Ω) (s : CommOmegaWord X Ω) :
    (CommOmegaContext.mul rest (.op θ idx others inner)).subst s =
      rest * CommOmegaWord.op θ
        (fun j ↦ if h : j = idx then inner.subst s else others ⟨j, h⟩) := by rfl

@[simp] lemma subst_mulLeft (a : CommOmegaWord X Ω) (u : CommOmegaContext X Ω)
    (s : CommOmegaWord X Ω) :
    (u.mulLeft a).subst s = a * u.subst s := by
  rcases u with p | ⟨rest, p⟩ <;> simp [mulLeft, CommOmegaContext.subst, mul_assoc]

/-- Left multiplication by an optional word `rest : Option (CommOmegaWord X Ω)`. -/
def mulOpt : Option (CommOmegaWord X Ω) → CommOmegaContext X Ω → CommOmegaContext X Ω
  | none, u => u
  | some a, u => u.mulLeft a

lemma mulOpt_none (u : CommOmegaContext X Ω) : u.mulOpt none = u := by rfl

lemma mulOpt_some (a : CommOmegaWord X Ω) (u : CommOmegaContext X Ω) :
    u.mulOpt (some a) = u.mulLeft a := by rfl

@[simp] lemma subst_mulOpt_none (u : CommOmegaContext X Ω) (s : CommOmegaWord X Ω) :
    (u.mulOpt none).subst s = u.subst s := by rfl

@[simp] lemma subst_mulOpt_some (a : CommOmegaWord X Ω) (u : CommOmegaContext X Ω)
    (s : CommOmegaWord X Ω) :
    (u.mulOpt (some a)).subst s = a * u.subst s := subst_mulLeft a u s

end CommOmegaContext

mutual
  /-- Compose a `PrimeContext` with an inner `CommOmegaContext`. -/
  def PrimeContext.comp {X : Type u} {Ω : ℕ+ → Type v} :
      PrimeContext X Ω → CommOmegaContext X Ω → CommOmegaContext X Ω
    | .hole, u₂ => u₂
    | .op θ idx others inner, u₂ =>
        CommOmegaContext.opWrap θ idx others (inner.comp u₂)

  /-- Compose two single-hole contexts $u_1, u_2 \in \mathcal{Q}^\star(X)$ so that
  $(u_1 \circ u_2)|_s = u_1|_{u_2|_s}$. -/
  def CommOmegaContext.comp {X : Type u} {Ω : ℕ+ → Type v} :
      CommOmegaContext X Ω → CommOmegaContext X Ω → CommOmegaContext X Ω
    | .prime p, u₂ => p.comp u₂
    | .mul rest p, u₂ => (p.comp u₂).mulLeft rest
end

namespace CommOmegaContext

variable {X : Type u} {Ω : ℕ+ → Type v}

@[simp] lemma hole_comp (u : CommOmegaContext X Ω) :
    (CommOmegaContext.hole : CommOmegaContext X Ω).comp u = u := by rfl

@[simp] theorem comp_hole (u : CommOmegaContext X Ω) :
    u.comp CommOmegaContext.hole = u := by
  refine @CommOmegaContext.rec X Ω
    (motive_1 := fun p ↦ p.comp CommOmegaContext.hole = .prime p)
    (motive_2 := fun u ↦ u.comp CommOmegaContext.hole = u)
    rfl
    (fun θ idx others inner ih ↦ by
      simp [PrimeContext.comp, ih, CommOmegaContext.opWrap])
    (fun p ih ↦ ih)
    (fun rest p ih ↦ by
      simp [CommOmegaContext.comp, ih, CommOmegaContext.mulLeft])
    u

/-- Substituting $s$ into `u₁.comp u₂` equals `u₁.subst (u₂.subst s)`. -/
@[simp] theorem subst_comp (u₁ u₂ : CommOmegaContext X Ω) (s : CommOmegaWord X Ω) :
    (u₁.comp u₂).subst s = u₁.subst (u₂.subst s) := by
  refine @CommOmegaContext.rec X Ω
    (motive_1 := fun p ↦ ∀ u₂, (p.comp u₂).subst s = p.subst (u₂.subst s))
    (motive_2 := fun u ↦ ∀ u₂, (u.comp u₂).subst s = u.subst (u₂.subst s))
    (fun _ ↦ rfl)
    (fun θ idx others inner ih u₂ ↦ by
      simp only [PrimeContext.comp, subst_opWrap]
      change CommOmegaWord.op θ _ = CommOmegaWord.op θ _
      congr 1; funext j; split_ifs with h
      · exact ih u₂
      · rfl)
    (fun p ih u₂ ↦ ih u₂)
    (fun rest p ih u₂ ↦ by
      simp only [CommOmegaContext.comp, subst_mulLeft, ih u₂]
      rfl)
    u₁ u₂

/-- Substitution into a fixed context `u : CommOmegaContext X Ω` is injective. -/
theorem subst_injective (u : CommOmegaContext X Ω) : Function.Injective u.subst := by
  refine @CommOmegaContext.rec X Ω
    (motive_1 := fun p ↦ Function.Injective p.subst)
    (motive_2 := fun u ↦ Function.Injective u.subst)
    (fun _ _ h ↦ h)
    (fun θ idx others inner ih s₁ s₂ h ↦ by
      change CommOmegaWord.op θ _ = CommOmegaWord.op θ _ at h
      have harg := congr_fun (CommOmegaWord.op_inj.mp h).2 idx
      simp only [↓reduceDIte] at harg
      exact ih harg)
    (fun p ih ↦ ih)
    (fun rest p ih s₁ s₂ h ↦ ih (mul_left_cancel h))
    u

/-- Every word `u.subst s` produced by context substitution has positive breadth. -/
lemma bre_subst_pos (u : CommOmegaContext X Ω) (s : CommOmegaWord X Ω) :
    0 < (u.subst s).bre :=
  CommOmegaWord.bre_pos _

end CommOmegaContext

/-! ### 2. Disjoint two-hole contexts $\mathcal{Q}^{\star_1, \star_2}(X)$ -/

/-- A disjoint two-hole commutative $(\star_1, \star_2)$-$\Omega$-word
$\Pi \in \mathcal{Q}^{\star_1, \star_2}(X)$. -/
inductive CommOmegaBiContext (X : Type u) (Ω : ℕ+ → Type v) : Type (max u v)
  | prod (rest : Option (CommOmegaWord X Ω))
      (left right : CommOmegaContext X Ω) : CommOmegaBiContext X Ω
  | diffOp (rest : Option (CommOmegaWord X Ω)) {t : ℕ+} (θ : Ω t) (idx₁ idx₂ : Fin t)
      (hne : idx₁ ≠ idx₂)
      (others : {j : Fin t // j ≠ idx₁ ∧ j ≠ idx₂} → CommOmegaWord X Ω)
      (inner₁ inner₂ : CommOmegaContext X Ω) : CommOmegaBiContext X Ω
  | wrapMul (a : CommOmegaWord X Ω) (inner : CommOmegaBiContext X Ω) :
      CommOmegaBiContext X Ω
  | wrapOp {t : ℕ+} (θ : Ω t) (idx : Fin t)
      (others : {j : Fin t // j ≠ idx} → CommOmegaWord X Ω)
      (inner : CommOmegaBiContext X Ω) : CommOmegaBiContext X Ω

namespace CommOmegaBiContext

variable {X : Type u} {Ω : ℕ+ → Type v}

/-- Left multiplication of a word by an optional prefix word. -/
def mulOptWord : Option (CommOmegaWord X Ω) → CommOmegaWord X Ω → CommOmegaWord X Ω
  | none, w => w
  | some a, w => a * w

/-- Substitute words $s_1, s_2 \in \mathcal{Q}(X)$ for $\star_1, \star_2$ in a two-hole context. -/
noncomputable def biSubst :
    CommOmegaBiContext X Ω → CommOmegaWord X Ω → CommOmegaWord X Ω → CommOmegaWord X Ω
  | .prod rest l r, s₁, s₂ => mulOptWord rest (l.subst s₁ * r.subst s₂)
  | .diffOp rest θ idx₁ idx₂ _ others c₁ c₂, s₁, s₂ =>
      mulOptWord rest (CommOmegaWord.op θ fun j ↦
        if h1 : j = idx₁ then c₁.subst s₁
        else if h2 : j = idx₂ then c₂.subst s₂
        else others ⟨j, h1, h2⟩)
  | .wrapMul a inner, s₁, s₂ => a * inner.biSubst s₁ s₂
  | .wrapOp θ idx others inner, s₁, s₂ =>
      CommOmegaWord.op θ fun j ↦
        if h : j = idx then inner.biSubst s₁ s₂ else others ⟨j, h⟩

/-- Specialize $\star_2 \mapsto v_2$ in a two-hole context to obtain a single-hole context
for $\star_1$. -/
noncomputable def leftHole :
    CommOmegaBiContext X Ω → CommOmegaWord X Ω → CommOmegaContext X Ω
  | .prod rest l r, v₂ => (l.mulLeft (r.subst v₂)).mulOpt rest
  | .diffOp rest θ idx₁ idx₂ _ others c₁ c₂, v₂ =>
      (CommOmegaContext.opWrap θ idx₁
        (fun j ↦ if h2 : j.1 = idx₂ then c₂.subst v₂ else others ⟨j.1, j.2, h2⟩)
        c₁).mulOpt rest
  | .wrapMul a inner, v₂ => (inner.leftHole v₂).mulLeft a
  | .wrapOp θ idx others inner, v₂ =>
      CommOmegaContext.opWrap θ idx others (inner.leftHole v₂)

/-- Specialize $\star_1 \mapsto v_1$ in a two-hole context to obtain a single-hole context
for $\star_2$. -/
noncomputable def rightHole :
    CommOmegaBiContext X Ω → CommOmegaWord X Ω → CommOmegaContext X Ω
  | .prod rest l r, v₁ => (r.mulLeft (l.subst v₁)).mulOpt rest
  | .diffOp rest θ idx₁ idx₂ _ others c₁ c₂, v₁ =>
      (CommOmegaContext.opWrap θ idx₂
        (fun j ↦ if h1 : j.1 = idx₁ then c₁.subst v₁ else others ⟨j.1, h1, j.2⟩)
        c₂).mulOpt rest
  | .wrapMul a inner, v₁ => (inner.rightHole v₁).mulLeft a
  | .wrapOp θ idx others inner, v₁ =>
      CommOmegaContext.opWrap θ idx others (inner.rightHole v₁)

/-- Substituting $s_1$ into `ctx.leftHole v₂` equals `ctx.biSubst s₁ v₂`. -/
@[simp] theorem subst_leftHole (ctx : CommOmegaBiContext X Ω) (s₁ v₂ : CommOmegaWord X Ω) :
    (ctx.leftHole v₂).subst s₁ = ctx.biSubst s₁ v₂ := by
  induction ctx with
  | prod rest l r =>
    cases rest with
    | none => simp [leftHole, biSubst, mulOptWord, mul_comm]
    | some a =>
      simp only [leftHole, biSubst, mulOptWord, CommOmegaContext.subst_mulOpt_some,
        CommOmegaContext.subst_mulLeft]
      rw [mul_comm (r.subst v₂) (l.subst s₁)]
  | diffOp rest θ idx₁ idx₂ hne others c₁ c₂ =>
    cases rest with
    | none => simp [leftHole, biSubst, mulOptWord]
    | some a => simp [leftHole, biSubst, mulOptWord]
  | wrapMul a inner ih =>
    simp [leftHole, biSubst, ih]
  | wrapOp θ idx others inner ih =>
    simp [leftHole, biSubst, ih]

/-- Substituting $s_2$ into `ctx.rightHole v₁` equals `ctx.biSubst v₁ s₂`. -/
@[simp] theorem subst_rightHole (ctx : CommOmegaBiContext X Ω) (v₁ s₂ : CommOmegaWord X Ω) :
    (ctx.rightHole v₁).subst s₂ = ctx.biSubst v₁ s₂ := by
  induction ctx with
  | prod rest l r =>
    cases rest with
    | none => simp [rightHole, biSubst, mulOptWord]
    | some a =>
      simp only [rightHole, biSubst, mulOptWord, CommOmegaContext.subst_mulOpt_some,
        CommOmegaContext.subst_mulLeft]
  | diffOp rest θ idx₁ idx₂ hne others c₁ c₂ =>
    cases rest with
    | none =>
      simp only [rightHole, biSubst, mulOptWord, CommOmegaContext.subst_mulOpt_none,
        CommOmegaContext.subst_opWrap]
      congr 1; funext j
      split_ifs with h2 h1 h1'
      · exact False.elim (hne (h1.symm.trans h2))
      · rfl
      · rfl
      · rfl
    | some a =>
      simp only [rightHole, biSubst, mulOptWord, CommOmegaContext.subst_mulOpt_some,
        CommOmegaContext.subst_opWrap]
      congr 2; funext j
      split_ifs with h2 h1 h1'
      · exact False.elim (hne (h1.symm.trans h2))
      · rfl
      · rfl
      · rfl
  | wrapMul a inner ih =>
    simp [rightHole, biSubst, ih]
  | wrapOp θ idx others inner ih =>
    simp [rightHole, biSubst, ih]

end CommOmegaBiContext

/-! ### 3. Exhaustive overlap classification for $u_1|_{v_1} = u_2|_{v_2}$ -/

private lemma multiset_sub_add_inter {α : Type*} [DecidableEq α] (m₁ m₂ : Multiset α) :
    (m₁ - m₂) + (m₁ ∩ m₂) = m₁ :=
  Multiset.ext.mpr fun x ↦ by
    simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_inter]
    omega

private lemma multiset_inter_add_sub {α : Type*} [DecidableEq α] (m₁ m₂ : Multiset α) :
    (m₁ ∩ m₂) + (m₂ - m₁) = m₂ :=
  Multiset.ext.mpr fun x ↦ by
    simp only [Multiset.count_add, Multiset.count_sub, Multiset.count_inter]
    omega

private lemma product_word_overlap {X : Type u} {Ω : ℕ+ → Type v}
    (rest₁ v₁ rest₂ v₂ : CommOmegaWord X Ω) (h : rest₁ * v₁ = rest₂ * v₂) :
    (∃ ctx : CommOmegaBiContext X Ω,
      ctx.leftHole v₂ = CommOmegaContext.mul rest₁ .hole ∧
      ctx.rightHole v₁ = CommOmegaContext.mul rest₂ .hole) ∨
    (∃ c : CommOmegaContext X Ω,
      v₁ = c.subst v₂ ∧
      CommOmegaContext.mul rest₂ .hole = (CommOmegaContext.mul rest₁ .hole).comp c) ∨
    (∃ c : CommOmegaContext X Ω,
      v₂ = c.subst v₁ ∧
      CommOmegaContext.mul rest₁ .hole = (CommOmegaContext.mul rest₂ .hole).comp c) ∨
    (∃ (ctx : CommOmegaContext X Ω) (a b : CommOmegaWord X Ω),
      a * v₁ = b * v₂ ∧
      (a * v₁).bre < v₁.bre + v₂.bre ∧
      CommOmegaContext.mul rest₁ .hole = ctx.comp (CommOmegaContext.mul a .hole) ∧
      CommOmegaContext.mul rest₂ .hole = ctx.comp (CommOmegaContext.mul b .hole)) := by
  classical
  have hf : rest₁.factors + v₁.factors = rest₂.factors + v₂.factors := by
    simpa [CommOmegaWord.factors_mul] using congrArg CommOmegaWord.factors h
  by_cases hg0 : v₁.factors ∩ v₂.factors = 0
  · have hv₂_le : v₂.factors ≤ rest₁.factors := by
      refine Multiset.le_iff_count.mpr fun x ↦ ?_
      have hx_add := congrArg (Multiset.count x) hf
      simp only [Multiset.count_add] at hx_add
      by_cases hxv₁ : x ∈ v₁.factors
      · by_cases hxv₂ : x ∈ v₂.factors
        · have hxg : x ∈ v₁.factors ∩ v₂.factors := Multiset.mem_inter.mpr ⟨hxv₁, hxv₂⟩
          rw [hg0] at hxg
          exact False.elim (Multiset.notMem_zero x hxg)
        · simp [Multiset.count_eq_zero.mpr hxv₂]
      · have hc0 : v₁.factors.count x = 0 := Multiset.count_eq_zero.mpr hxv₁
        omega
    have hrest₁_fac : rest₁.factors = (rest₁.factors - v₂.factors) + v₂.factors :=
      (tsub_add_cancel_of_le hv₂_le).symm
    have hrest₂_fac : rest₂.factors = (rest₁.factors - v₂.factors) + v₁.factors :=
      Multiset.ext.mpr fun x ↦ by
        have h1 := congrArg (Multiset.count x) hf
        have h2 := Multiset.le_iff_count.mp hv₂_le x
        simp only [Multiset.count_add, Multiset.count_sub] at h1 ⊢
        omega
    by_cases hc0 : rest₁.factors - v₂.factors = 0
    · rw [hc0, zero_add] at hrest₁_fac hrest₂_fac
      have hr₁ : rest₁ = v₂ := CommOmegaWord.factors_injective hrest₁_fac
      have hr₂ : rest₂ = v₁ := CommOmegaWord.factors_injective hrest₂_fac
      rw [hr₁, hr₂]
      refine Or.inl ⟨.prod none .hole .hole, ?_, ?_⟩ <;>
        simp [CommOmegaBiContext.leftHole, CommOmegaBiContext.rightHole,
          CommOmegaContext.hole, CommOmegaContext.mulLeft, CommOmegaContext.mulOpt]
    · obtain ⟨cw, hcw⟩ : ∃ cw : CommOmegaWord X Ω, cw.factors = rest₁.factors - v₂.factors :=
        ⟨_, CommOmegaWord.factors_ofFactors _ hc0⟩
      have hr₁ : rest₁ = cw * v₂ := CommOmegaWord.factors_injective (by
        rw [CommOmegaWord.factors_mul, hcw, ← hrest₁_fac])
      have hr₂ : rest₂ = cw * v₁ := CommOmegaWord.factors_injective (by
        rw [CommOmegaWord.factors_mul, hcw, ← hrest₂_fac])
      rw [hr₁, hr₂]
      refine Or.inl ⟨.prod (some cw) .hole .hole, ?_, ?_⟩ <;>
        simp [CommOmegaBiContext.leftHole, CommOmegaBiContext.rightHole,
          CommOmegaContext.hole, CommOmegaContext.mulLeft, CommOmegaContext.mulOpt]
  · by_cases hgv₁ : v₁.factors - v₂.factors = 0
    · have hv₁_le : v₁.factors ≤ v₂.factors := Multiset.le_iff_count.mpr fun x ↦ by
        have hx := congrArg (Multiset.count x) hgv₁
        simp only [Multiset.count_sub, Multiset.count_zero] at hx
        omega
      by_cases hd0 : v₂.factors - v₁.factors = 0
      · have hv_eq : v₁ = v₂ := CommOmegaWord.factors_injective (by
          have hcan := tsub_add_cancel_of_le hv₁_le
          rw [hd0, zero_add] at hcan
          exact hcan)
        rw [hv_eq] at h
        have hr_eq : rest₁ = rest₂ := mul_right_cancel h
        rw [hv_eq, hr_eq]
        exact Or.inr (Or.inl ⟨.hole, rfl, rfl⟩)
      · obtain ⟨dw, hdw⟩ : ∃ dw : CommOmegaWord X Ω, dw.factors = v₂.factors - v₁.factors :=
          ⟨_, CommOmegaWord.factors_ofFactors _ hd0⟩
        have hv₂_eq : v₂ = dw * v₁ := CommOmegaWord.factors_injective (by
          rw [CommOmegaWord.factors_mul, hdw, tsub_add_cancel_of_le hv₁_le])
        have hrest₁_eq : rest₁ = rest₂ * dw := by
          apply mul_right_cancel (b := v₁)
          rw [h, hv₂_eq, mul_assoc]
        refine Or.inr (Or.inr (Or.inl ⟨.mul dw .hole, hv₂_eq, ?_⟩))
        rw [hrest₁_eq]
        rfl
    · by_cases hgv₂ : v₂.factors - v₁.factors = 0
      · have hv₂_le : v₂.factors ≤ v₁.factors := Multiset.le_iff_count.mpr fun x ↦ by
          have hx := congrArg (Multiset.count x) hgv₂
          simp only [Multiset.count_sub, Multiset.count_zero] at hx
          omega
        obtain ⟨dw, hdw⟩ : ∃ dw : CommOmegaWord X Ω, dw.factors = v₁.factors - v₂.factors :=
          ⟨_, CommOmegaWord.factors_ofFactors _ hgv₁⟩
        have hv₁_eq : v₁ = dw * v₂ := CommOmegaWord.factors_injective (by
          rw [CommOmegaWord.factors_mul, hdw, tsub_add_cancel_of_le hv₂_le])
        have hrest₂_eq : rest₂ = rest₁ * dw := by
          apply mul_right_cancel (b := v₂)
          rw [← h, hv₁_eq, mul_assoc]
        refine Or.inr (Or.inl ⟨.mul dw .hole, hv₁_eq, ?_⟩)
        rw [hrest₂_eq]
        rfl
      · obtain ⟨a, ha⟩ : ∃ a : CommOmegaWord X Ω, a.factors = v₂.factors - v₁.factors :=
          ⟨_, CommOmegaWord.factors_ofFactors _ hgv₂⟩
        obtain ⟨b, hb⟩ : ∃ b : CommOmegaWord X Ω, b.factors = v₁.factors - v₂.factors :=
          ⟨_, CommOmegaWord.factors_ofFactors _ hgv₁⟩
        have hab_eq : a * v₁ = b * v₂ := by
          apply CommOmegaWord.factors_injective
          rw [CommOmegaWord.factors_mul, CommOmegaWord.factors_mul, ha, hb]
          exact Multiset.ext.mpr fun x ↦ by
            simp only [Multiset.count_add, Multiset.count_sub]
            omega
        have hab_bre : (a * v₁).bre < v₁.bre + v₂.bre := by
          have hg_pos : 0 < (v₁.factors ∩ v₂.factors).card := Multiset.card_pos.mpr hg0
          have hv₁_card : v₁.factors.card =
              (v₁.factors - v₂.factors).card + (v₁.factors ∩ v₂.factors).card := by
            rw [← Multiset.card_add, multiset_sub_add_inter]
          have hv₂_card : v₂.factors.card =
              (v₁.factors ∩ v₂.factors).card + (v₂.factors - v₁.factors).card := by
            rw [← Multiset.card_add, multiset_inter_add_sub]
          simp only [CommOmegaWord.bre_def, CommOmegaWord.factors_mul, Multiset.card_add, ha]
          omega
        have ha_le : a.factors ≤ rest₁.factors := by
          refine Multiset.le_iff_count.mpr fun x ↦ ?_
          have hx_hf := congrArg (Multiset.count x) hf
          have hx_a : a.factors.count x = v₂.factors.count x - v₁.factors.count x := by
            rw [ha, Multiset.count_sub]
          simp only [Multiset.count_add] at hx_hf
          omega
        have hrest₁_fac : rest₁.factors = (rest₁.factors - a.factors) + a.factors :=
          (tsub_add_cancel_of_le ha_le).symm
        have hrest₂_fac : rest₂.factors = (rest₁.factors - a.factors) + b.factors :=
          Multiset.ext.mpr fun x ↦ by
            have hx_hf := congrArg (Multiset.count x) hf
            have hx_eq := congrArg (Multiset.count x) (congrArg CommOmegaWord.factors hab_eq)
            have hx_ha := Multiset.le_iff_count.mp ha_le x
            simp only [CommOmegaWord.factors_mul, Multiset.count_add, Multiset.count_sub]
              at hx_hf hx_eq ⊢
            omega
        by_cases hc0 : rest₁.factors - a.factors = 0
        · rw [hc0, zero_add] at hrest₁_fac hrest₂_fac
          have hr₁ : rest₁ = a := CommOmegaWord.factors_injective hrest₁_fac
          have hr₂ : rest₂ = b := CommOmegaWord.factors_injective hrest₂_fac
          refine Or.inr (Or.inr (Or.inr ⟨.hole, a, b, hab_eq, hab_bre, ?_, ?_⟩))
          · rw [hr₁]; rfl
          · rw [hr₂]; rfl
        · obtain ⟨cw, hcw⟩ : ∃ cw : CommOmegaWord X Ω, cw.factors = rest₁.factors - a.factors :=
            ⟨_, CommOmegaWord.factors_ofFactors _ hc0⟩
          have hr₁ : rest₁ = cw * a := CommOmegaWord.factors_injective (by
            rw [CommOmegaWord.factors_mul, hcw, ← hrest₁_fac])
          have hr₂ : rest₂ = cw * b := CommOmegaWord.factors_injective (by
            rw [CommOmegaWord.factors_mul, hcw, ← hrest₂_fac])
          refine Or.inr (Or.inr (Or.inr ⟨.mul cw .hole, a, b, hab_eq, hab_bre, ?_, ?_⟩))
          · rw [hr₁]; rfl
          · rw [hr₂]; rfl

private lemma prime_vs_word_mul {X : Type u} {Ω : ℕ+ → Type v}
    {rest₁ : CommOmegaWord X Ω} {q₁ : CommOmegaPrime X Ω} {rest₂ v₂ : CommOmegaWord X Ω}
    (h : rest₁ * CommOmegaWord.ofPrime q₁ = rest₂ * v₂) :
    (∃ c : CommOmegaWord X Ω,
      rest₂ = c * CommOmegaWord.ofPrime q₁ ∧ rest₁ = c * v₂) ∨
    (rest₂ = CommOmegaWord.ofPrime q₁ ∧ rest₁ = v₂) ∨
    (∃ c : CommOmegaWord X Ω,
      v₂ = c * CommOmegaWord.ofPrime q₁ ∧ rest₁ = rest₂ * c) ∨
    (v₂ = CommOmegaWord.ofPrime q₁ ∧ rest₁ = rest₂) := by
  classical
  have hf : rest₁.factors + {q₁} = rest₂.factors + v₂.factors := by
    simpa [CommOmegaWord.factors_mul, CommOmegaWord.factors_ofPrime] using
      congrArg CommOmegaWord.factors h
  have hmem : q₁ ∈ rest₂.factors + v₂.factors := by
    rw [← hf]
    exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self q₁))
  rcases Multiset.mem_add.mp hmem with hq_rest₂ | hq_v₂
  · obtain ⟨c, hc⟩ := Multiset.exists_cons_of_mem hq_rest₂
    have hc' : rest₂.factors = c + {q₁} := by
      rw [hc, ← Multiset.singleton_add, add_comm]
    by_cases hc0 : c = 0
    · rw [hc0, zero_add] at hc'
      have hr₂ : rest₂ = CommOmegaWord.ofPrime q₁ := CommOmegaWord.factors_injective (by
        simpa [CommOmegaWord.factors_ofPrime] using hc')
      rw [hr₂] at h ⊢
      have hr₁ : rest₁ = v₂ := by
        apply mul_right_cancel (b := CommOmegaWord.ofPrime q₁)
        simpa [mul_comm] using h
      exact Or.inr (Or.inl ⟨rfl, hr₁⟩)
    · set cw := CommOmegaWord.ofFactors c hc0
      have hr₂ : rest₂ = cw * CommOmegaWord.ofPrime q₁ := CommOmegaWord.factors_injective (by
        simpa [cw, CommOmegaWord.factors_mul, CommOmegaWord.factors_ofPrime,
          CommOmegaWord.factors_ofFactors] using hc')
      have hr₁ : rest₁ = cw * v₂ := by
        apply mul_right_cancel (b := CommOmegaWord.ofPrime q₁)
        rw [h, hr₂, mul_right_comm]
      exact Or.inl ⟨cw, hr₂, hr₁⟩
  · obtain ⟨c, hc⟩ := Multiset.exists_cons_of_mem hq_v₂
    have hc' : v₂.factors = c + {q₁} := by
      rw [hc, ← Multiset.singleton_add, add_comm]
    by_cases hc0 : c = 0
    · rw [hc0, zero_add] at hc'
      have hv₂ : v₂ = CommOmegaWord.ofPrime q₁ := CommOmegaWord.factors_injective (by
        simpa [CommOmegaWord.factors_ofPrime] using hc')
      rw [hv₂] at h ⊢
      have hr₁ : rest₁ = rest₂ := mul_right_cancel h
      exact Or.inr (Or.inr (Or.inr ⟨rfl, hr₁⟩))
    · set cw := CommOmegaWord.ofFactors c hc0
      have hv₂ : v₂ = cw * CommOmegaWord.ofPrime q₁ := CommOmegaWord.factors_injective (by
        simpa [cw, CommOmegaWord.factors_mul, CommOmegaWord.factors_ofPrime,
          CommOmegaWord.factors_ofFactors] using hc')
      have hr₁ : rest₁ = rest₂ * cw := by
        apply mul_right_cancel (b := CommOmegaWord.ofPrime q₁)
        rw [h, hv₂, ← mul_assoc]
      exact Or.inr (Or.inr (Or.inl ⟨cw, hv₂, hr₁⟩))

private lemma prime_vs_prime_mul {X : Type u} {Ω : ℕ+ → Type v}
    {rest₁ rest₂ : CommOmegaWord X Ω} {q₁ q₂ : CommOmegaPrime X Ω}
    (h : rest₁ * CommOmegaWord.ofPrime q₁ = rest₂ * CommOmegaWord.ofPrime q₂) :
    (q₁ = q₂ ∧ rest₁ = rest₂) ∨
    (∃ c : CommOmegaWord X Ω,
      rest₁ = c * CommOmegaWord.ofPrime q₂ ∧ rest₂ = c * CommOmegaWord.ofPrime q₁) ∨
    (rest₁ = CommOmegaWord.ofPrime q₂ ∧ rest₂ = CommOmegaWord.ofPrime q₁) := by
  by_cases hq : q₁ = q₂
  · subst hq
    exact Or.inl ⟨rfl, mul_right_cancel h⟩
  · classical
    have hf : rest₁.factors + {q₁} = rest₂.factors + {q₂} := by
      simpa [CommOmegaWord.factors_mul, CommOmegaWord.factors_ofPrime] using
        congrArg CommOmegaWord.factors h
    have hq₁_mem : q₁ ∈ rest₂.factors := by
      have h1 : q₁ ∈ rest₂.factors + {q₂} := hf ▸
        Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self q₁))
      rcases Multiset.mem_add.mp h1 with hmem | hsing
      · exact hmem
      · exact False.elim (hq (Multiset.mem_singleton.mp hsing))
    obtain ⟨c, hc⟩ := Multiset.exists_cons_of_mem hq₁_mem
    have hc' : rest₂.factors = c + {q₁} := by
      rw [hc, ← Multiset.singleton_add, add_comm]
    have hc₁ : rest₁.factors = c + {q₂} := by
      have h1 : rest₁.factors + {q₁} = (c + {q₂}) + {q₁} := by
        rw [hf, hc', add_right_comm]
      exact add_right_cancel h1
    by_cases hc0 : c = 0
    · rw [hc0, zero_add] at hc' hc₁
      exact Or.inr (Or.inr ⟨CommOmegaWord.factors_injective (by
        simpa [CommOmegaWord.factors_ofPrime] using hc₁),
        CommOmegaWord.factors_injective (by
          simpa [CommOmegaWord.factors_ofPrime] using hc')⟩)
    · set cw := CommOmegaWord.ofFactors c hc0
      refine Or.inr (Or.inl ⟨cw, ?_, ?_⟩)
      · exact CommOmegaWord.factors_injective (by
          simpa [cw, CommOmegaWord.factors_mul, CommOmegaWord.factors_ofPrime,
            CommOmegaWord.factors_ofFactors] using hc₁)
      · exact CommOmegaWord.factors_injective (by
          simpa [cw, CommOmegaWord.factors_mul, CommOmegaWord.factors_ofPrime,
            CommOmegaWord.factors_ofFactors] using hc')

/-- **Exhaustive Overlap Classification**: whenever two substitutions
$u_1|_{v_1} = u_2|_{v_2}$ produce the same word $w \in \mathcal{Q}(X)$, one of four mutually
covering cases occurs:
1. **Disjoint**: $\exists \Pi \in \mathcal{Q}^{\star_1, \star_2}(X)$ such that
   $u_1 = \Pi|_{\star_1, v_2}$ and $u_2 = \Pi|_{v_1, \star_2}$;
2. **Intersection**: $\exists \Pi \in \mathcal{Q}^\star(X)$ and $a, b \in \mathcal{Q}(X)$ with
   $a v_1 = b v_2$, $\mathrm{bre}(a v_1) < \mathrm{bre}(v_1) + \mathrm{bre}(v_2)$,
   $u_1 = \Pi|_{a \star}$, and $u_2 = \Pi|_{b \star}$;
3. **Left inclusion**: $\exists c \in \mathcal{Q}^\star(X)$ such that $v_1 = c|_{v_2}$ and
   $u_2 = u_1 \circ c$;
4. **Right inclusion**: $\exists c \in \mathcal{Q}^\star(X)$ such that $v_2 = c|_{v_1}$ and
   $u_1 = u_2 \circ c$. -/
theorem overlap_classification {X : Type u} {Ω : ℕ+ → Type v}
    (u₁ u₂ : CommOmegaContext X Ω) (v₁ v₂ : CommOmegaWord X Ω)
    (h : u₁.subst v₁ = u₂.subst v₂) :
    (∃ ctx : CommOmegaBiContext X Ω,
      ctx.leftHole v₂ = u₁ ∧ ctx.rightHole v₁ = u₂) ∨
    (∃ (ctx : CommOmegaContext X Ω) (a b : CommOmegaWord X Ω),
      a * v₁ = b * v₂ ∧
      (a * v₁).bre < v₁.bre + v₂.bre ∧
      u₁ = ctx.comp (CommOmegaContext.mul a .hole) ∧
      u₂ = ctx.comp (CommOmegaContext.mul b .hole)) ∨
    (∃ c : CommOmegaContext X Ω,
      v₁ = c.subst v₂ ∧ u₂ = u₁.comp c) ∨
    (∃ c : CommOmegaContext X Ω,
      v₂ = c.subst v₁ ∧ u₁ = u₂.comp c) := by
  let P : CommOmegaContext X Ω → Prop := fun u₁ ↦
    ∀ u₂ : CommOmegaContext X Ω, u₁.subst v₁ = u₂.subst v₂ →
      (∃ ctx : CommOmegaBiContext X Ω,
        ctx.leftHole v₂ = u₁ ∧ ctx.rightHole v₁ = u₂) ∨
      (∃ (ctx : CommOmegaContext X Ω) (a b : CommOmegaWord X Ω),
        a * v₁ = b * v₂ ∧
        (a * v₁).bre < v₁.bre + v₂.bre ∧
        u₁ = ctx.comp (CommOmegaContext.mul a .hole) ∧
        u₂ = ctx.comp (CommOmegaContext.mul b .hole)) ∨
      (∃ c : CommOmegaContext X Ω,
        v₁ = c.subst v₂ ∧ u₂ = u₁.comp c) ∨
      (∃ c : CommOmegaContext X Ω,
        v₂ = c.subst v₁ ∧ u₁ = u₂.comp c)
  revert u₂ h
  refine @CommOmegaContext.rec.{0, u, v} X Ω
    (motive_1 := fun p₁ ↦ P (.prime p₁))
    (motive_2 := P) ?_ ?_ ?_ ?_ u₁
  · intro u₂ h
    exact Or.inr (Or.inr (Or.inl ⟨u₂, h, rfl⟩))
  · intro t₁ θ₁ idx₁ others₁ inner₁ ih₁ u₂ h
    rcases u₂ with p₂ | ⟨rest₂, p₂⟩
    · cases p₂ with
      | hole =>
        exact Or.inr (Or.inr (Or.inr ⟨CommOmegaContext.opWrap θ₁ idx₁ others₁ inner₁, h.symm,
          rfl⟩))
      | op θ₂ idx₂ others₂ inner₂ =>
        change CommOmegaWord.op θ₁ _ = CommOmegaWord.op θ₂ _ at h
        rw [CommOmegaWord.op_def, CommOmegaWord.op_def, CommOmegaWord.ofPrime_inj,
          CommOmegaPrime.op_inj_iff] at h
        rcases h with ⟨ht, hθ, hargs⟩
        subst ht; subst hθ
        have hcast : ∀ (h : t₁.val = t₁.val) (i : Fin t₁), Fin.cast h i = i :=
          fun _ _ ↦ Fin.ext rfl
        have hargs' : ∀ i : Fin t₁,
            (if h : i = idx₁ then inner₁.subst v₁ else others₁ ⟨i, h⟩) =
            (if h : i = idx₂ then inner₂.subst v₂ else others₂ ⟨i, h⟩) := by
          intro i
          simpa [hcast] using hargs i
        by_cases hidx : idx₁ = idx₂
        · subst hidx
          have hinner : inner₁.subst v₁ = inner₂.subst v₂ := by
            have := hargs' idx₁
            simpa using this
          have hoth : others₁ = others₂ := by
            funext ⟨j, hj⟩
            have := hargs' j
            simpa [hj] using this
          subst hoth
          rcases ih₁ inner₂ hinner with
            ⟨ctx, hL, hR⟩ | ⟨ctx, a, b, hab, hbre, hu₁, hu₂⟩ | ⟨c, hv, hu⟩ | ⟨c, hv, hu⟩
          · refine Or.inl ⟨.wrapOp θ₁ idx₁ others₁ ctx, ?_, ?_⟩
            · simp [CommOmegaBiContext.leftHole, CommOmegaContext.opWrap, hL]
            · simp [CommOmegaBiContext.rightHole, CommOmegaContext.opWrap, hR]
          · refine Or.inr (Or.inl ⟨CommOmegaContext.opWrap θ₁ idx₁ others₁ ctx, a, b, hab, hbre,
              ?_, ?_⟩) <;>
              simp [CommOmegaContext.comp, PrimeContext.comp, CommOmegaContext.opWrap, hu₁, hu₂]
          · refine Or.inr (Or.inr (Or.inl ⟨c, hv, ?_⟩))
            simp [CommOmegaContext.comp, PrimeContext.comp, CommOmegaContext.opWrap, hu]
          · refine Or.inr (Or.inr (Or.inr ⟨c, hv, ?_⟩))
            simp [CommOmegaContext.comp, PrimeContext.comp, CommOmegaContext.opWrap, hu]
        · let others' : {j : Fin t₁ // j ≠ idx₁ ∧ j ≠ idx₂} → CommOmegaWord X Ω :=
            fun j ↦ others₁ ⟨j.1, j.2.1⟩
          refine Or.inl ⟨.diffOp none θ₁ idx₁ idx₂ hidx others' inner₁ inner₂, ?_, ?_⟩
          · simp only [CommOmegaBiContext.leftHole, CommOmegaContext.mulOpt,
              CommOmegaContext.opWrap]
            have hfun₁ : (fun j : {j : Fin t₁ // j ≠ idx₁} ↦
                if h2 : j.1 = idx₂ then inner₂.subst v₂ else others' ⟨j.1, j.2, h2⟩) =
                others₁ := by
              funext ⟨j, hj1⟩
              split_ifs with hj2
              · subst hj2
                have := hargs' j
                simpa [Ne.symm hidx] using this.symm
              · rfl
            rw [hfun₁]
          · simp only [CommOmegaBiContext.rightHole, CommOmegaContext.mulOpt,
              CommOmegaContext.opWrap]
            have hfun₂ : (fun j : {j : Fin t₁ // j ≠ idx₂} ↦
                if h1 : j.1 = idx₁ then inner₁.subst v₁ else others' ⟨j.1, h1, j.2⟩) =
                others₂ := by
              funext ⟨j, hj2⟩
              split_ifs with hj1
              · subst hj1
                have := hargs' j
                simpa [hidx] using this
              · have := hargs' j
                simpa [hj1, hj2] using this
            rw [hfun₂]
    · simp only [CommOmegaContext.subst, PrimeContext.subst, CommOmegaWord.op_def] at h
      exact False.elim (CommOmegaWord.ofPrime_ne_mul _ _ _ h)
  · intro p₁ ih₁ u₂ h
    exact ih₁ u₂ h
  · intro rest₁ p₁ ih₁ u₂ h
    cases p₁ with
    | hole =>
      rcases u₂ with p₂ | ⟨rest₂, p₂⟩
      · cases p₂ with
        | hole =>
          exact Or.inr (Or.inr (Or.inr ⟨CommOmegaContext.mul rest₁ PrimeContext.hole, h.symm,
            rfl⟩))
        | op θ₂ idx₂ others₂ inner₂ =>
          simp only [CommOmegaContext.subst, PrimeContext.subst, CommOmegaWord.op_def] at h
          exact False.elim (CommOmegaWord.ofPrime_ne_mul _ _ _ h.symm)
      · cases p₂ with
        | hole =>
          simp only [CommOmegaContext.subst_mul_hole] at h
          rcases product_word_overlap rest₁ v₁ rest₂ v₂ h with
            ⟨ctx, hL, hR⟩ | ⟨c, hv, hu⟩ | ⟨c, hv, hu⟩ | ⟨ctx, a, b, hab, hbre, hu₁, hu₂⟩
          · exact Or.inl ⟨ctx, hL, hR⟩
          · exact Or.inr (Or.inr (Or.inl ⟨c, hv, hu⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨c, hv, hu⟩))
          · exact Or.inr (Or.inl ⟨ctx, a, b, hab, hbre, hu₁, hu₂⟩)
        | op θ₂ idx₂ others₂ inner₂ =>
          set q₂ : CommOmegaPrime X Ω := CommOmegaPrime.op θ₂ fun j ↦
            if h : j = idx₂ then inner₂.subst v₂ else others₂ ⟨j, h⟩
          have hq₂_subst : CommOmegaWord.ofPrime q₂ =
              (CommOmegaContext.opWrap θ₂ idx₂ others₂ inner₂).subst v₂ := by
            rw [CommOmegaContext.subst_opWrap, CommOmegaWord.op_def]
          have h' : rest₁ * v₁ = rest₂ * CommOmegaWord.ofPrime q₂ := by
            rw [hq₂_subst]; exact h
          rcases prime_vs_word_mul h'.symm with
            ⟨c, hr₁, hr₂⟩ | ⟨hr₁, hr₂⟩ | ⟨c, hv₁, hr₂⟩ | ⟨hv₁, hr₂⟩
          · subst hr₁; subst hr₂
            refine Or.inl ⟨.prod (some c) .hole (.opWrap θ₂ idx₂ others₂ inner₂), ?_, ?_⟩
            · simp [CommOmegaBiContext.leftHole, CommOmegaContext.hole,
                CommOmegaContext.mulOpt, CommOmegaContext.mulLeft, hq₂_subst,
                CommOmegaContext.opWrap]
            · simp [CommOmegaBiContext.rightHole, CommOmegaContext.hole,
                CommOmegaContext.mulOpt, CommOmegaContext.mulLeft, CommOmegaContext.opWrap]
          · subst hr₁; subst hr₂
            refine Or.inl ⟨.prod none .hole (.opWrap θ₂ idx₂ others₂ inner₂), ?_, ?_⟩
            · simp [CommOmegaBiContext.leftHole, CommOmegaContext.hole,
                CommOmegaContext.mulOpt, CommOmegaContext.mulLeft, hq₂_subst,
                CommOmegaContext.opWrap]
            · simp [CommOmegaBiContext.rightHole, CommOmegaContext.hole,
                CommOmegaContext.mulOpt, CommOmegaContext.mulLeft, CommOmegaContext.opWrap]
          · subst hv₁; subst hr₂
            refine Or.inr (Or.inr (Or.inl ⟨.mul c (.op θ₂ idx₂ others₂ inner₂), ?_, ?_⟩))
            · simp [hq₂_subst]
            · simp [CommOmegaContext.comp, PrimeContext.comp, CommOmegaContext.mulLeft]
          · subst hv₁; subst hr₂
            refine Or.inr (Or.inr (Or.inl ⟨.opWrap θ₂ idx₂ others₂ inner₂, hq₂_subst, ?_⟩))
            simp [CommOmegaContext.comp, PrimeContext.comp, CommOmegaContext.mulLeft,
              CommOmegaContext.opWrap]
    | op θ₁ idx₁ others₁ inner₁ =>
      rcases u₂ with p₂ | ⟨rest₂, p₂⟩
      · cases p₂ with
        | hole =>
          exact Or.inr (Or.inr (Or.inr ⟨CommOmegaContext.mul rest₁ (.op θ₁ idx₁ others₁ inner₁),
            h.symm, rfl⟩))
        | op θ₂ idx₂ others₂ inner₂ =>
          simp only [CommOmegaContext.subst, PrimeContext.subst, CommOmegaWord.op_def] at h
          exact False.elim (CommOmegaWord.ofPrime_ne_mul _ _ _ h.symm)
      · cases p₂ with
        | hole =>
          set q₁ : CommOmegaPrime X Ω := CommOmegaPrime.op θ₁ fun j ↦
            if h : j = idx₁ then inner₁.subst v₁ else others₁ ⟨j, h⟩
          have hq₁_subst : CommOmegaWord.ofPrime q₁ =
              (CommOmegaContext.opWrap θ₁ idx₁ others₁ inner₁).subst v₁ := by
            rw [CommOmegaContext.subst_opWrap, CommOmegaWord.op_def]
          have h' : rest₁ * CommOmegaWord.ofPrime q₁ = rest₂ * v₂ := by
            rw [hq₁_subst]; exact h
          rcases prime_vs_word_mul h' with
            ⟨c, hr₂, hr₁⟩ | ⟨hr₂, hr₁⟩ | ⟨c, hv₂, hr₁⟩ | ⟨hv₂, hr₁⟩
          · subst hr₁; subst hr₂
            refine Or.inl ⟨.prod (some c) (.opWrap θ₁ idx₁ others₁ inner₁) .hole, ?_, ?_⟩
            · simp [CommOmegaBiContext.leftHole, CommOmegaContext.hole,
                CommOmegaContext.mulOpt, CommOmegaContext.mulLeft, CommOmegaContext.opWrap]
            · simp [CommOmegaBiContext.rightHole, CommOmegaContext.hole,
                CommOmegaContext.mulOpt, CommOmegaContext.mulLeft, hq₁_subst,
                CommOmegaContext.opWrap]
          · subst hr₁; subst hr₂
            refine Or.inl ⟨.prod none (.opWrap θ₁ idx₁ others₁ inner₁) .hole, ?_, ?_⟩
            · simp [CommOmegaBiContext.leftHole, CommOmegaContext.hole,
                CommOmegaContext.mulOpt, CommOmegaContext.mulLeft, CommOmegaContext.opWrap]
            · simp [CommOmegaBiContext.rightHole, CommOmegaContext.hole,
                CommOmegaContext.mulOpt, CommOmegaContext.mulLeft, hq₁_subst,
                CommOmegaContext.opWrap]
          · subst hv₂; subst hr₁
            refine Or.inr (Or.inr (Or.inr ⟨.mul c (.op θ₁ idx₁ others₁ inner₁), ?_, ?_⟩))
            · simp [hq₁_subst]
            · simp [CommOmegaContext.comp, PrimeContext.comp, CommOmegaContext.mulLeft]
          · subst hv₂; subst hr₁
            refine Or.inr (Or.inr (Or.inr ⟨.opWrap θ₁ idx₁ others₁ inner₁, hq₁_subst, ?_⟩))
            simp [CommOmegaContext.comp, PrimeContext.comp, CommOmegaContext.mulLeft,
              CommOmegaContext.opWrap]
        | op θ₂ idx₂ others₂ inner₂ =>
          set q₁ : CommOmegaPrime X Ω := CommOmegaPrime.op θ₁ fun j ↦
            if h : j = idx₁ then inner₁.subst v₁ else others₁ ⟨j, h⟩
          set q₂ : CommOmegaPrime X Ω := CommOmegaPrime.op θ₂ fun j ↦
            if h : j = idx₂ then inner₂.subst v₂ else others₂ ⟨j, h⟩
          have hq₁_subst : CommOmegaWord.ofPrime q₁ =
              (CommOmegaContext.opWrap θ₁ idx₁ others₁ inner₁).subst v₁ := by
            rw [CommOmegaContext.subst_opWrap, CommOmegaWord.op_def]
          have hq₂_subst : CommOmegaWord.ofPrime q₂ =
              (CommOmegaContext.opWrap θ₂ idx₂ others₂ inner₂).subst v₂ := by
            rw [CommOmegaContext.subst_opWrap, CommOmegaWord.op_def]
          have h' : rest₁ * CommOmegaWord.ofPrime q₁ = rest₂ * CommOmegaWord.ofPrime q₂ := by
            rw [hq₁_subst, hq₂_subst]; exact h
          rcases prime_vs_prime_mul h' with
            ⟨hq_eq, rfl⟩ | ⟨c, hr₁, hr₂⟩ | ⟨hr₁, hr₂⟩
          · have hprime_eq : (CommOmegaContext.opWrap θ₁ idx₁ others₁ inner₁).subst v₁ =
                (CommOmegaContext.opWrap θ₂ idx₂ others₂ inner₂).subst v₂ := by
              rw [← hq₁_subst, ← hq₂_subst, hq_eq]
            rcases ih₁ (CommOmegaContext.opWrap θ₂ idx₂ others₂ inner₂) hprime_eq with
              ⟨ctx, hL, hR⟩ | ⟨ctx, a, b, hab, hbre, hu₁, hu₂⟩ | ⟨c, hv, hu⟩ | ⟨c, hv, hu⟩
            · refine Or.inl ⟨.wrapMul rest₁ ctx, ?_, ?_⟩
              · simp [CommOmegaBiContext.leftHole, hL, CommOmegaContext.mulLeft]
              · simp [CommOmegaBiContext.rightHole, hR, CommOmegaContext.mulLeft,
                  CommOmegaContext.opWrap]
            · refine Or.inr (Or.inl ⟨ctx.mulLeft rest₁, a, b, hab, hbre, ?_, ?_⟩)
              · rcases ctx with p | ⟨r, p⟩
                · change CommOmegaContext.prime _ = p.comp _ at hu₁
                  change _ = (CommOmegaContext.mul rest₁ p).comp _
                  simp only [CommOmegaContext.comp, ← hu₁, CommOmegaContext.mulLeft]
                · exfalso
                  change CommOmegaContext.prime _ =
                    (CommOmegaContext.mul r p).comp (CommOmegaContext.mul a .hole) at hu₁
                  cases hp : p.comp (CommOmegaContext.mul a .hole) <;>
                    simp [CommOmegaContext.comp, hp, CommOmegaContext.mulLeft] at hu₁
              · rcases ctx with p | ⟨r, p⟩
                · change CommOmegaContext.prime _ = p.comp _ at hu₂
                  change _ = (CommOmegaContext.mul rest₁ p).comp _
                  simp only [CommOmegaContext.comp, ← hu₂, CommOmegaContext.mulLeft]
                · exfalso
                  change CommOmegaContext.prime _ =
                    (CommOmegaContext.mul r p).comp (CommOmegaContext.mul b .hole) at hu₂
                  cases hp : p.comp (CommOmegaContext.mul b .hole) <;>
                    simp [CommOmegaContext.comp, hp, CommOmegaContext.mulLeft] at hu₂
            · refine Or.inr (Or.inr (Or.inl ⟨c, hv, ?_⟩))
              exact congrArg (CommOmegaContext.mulLeft rest₁) hu
            · refine Or.inr (Or.inr (Or.inr ⟨c, hv, ?_⟩))
              exact congrArg (CommOmegaContext.mulLeft rest₁) hu
          · subst hr₁; subst hr₂
            refine Or.inl ⟨.prod (some c) (.opWrap θ₁ idx₁ others₁ inner₁)
              (.opWrap θ₂ idx₂ others₂ inner₂), ?_, ?_⟩
            · simp [CommOmegaBiContext.leftHole, CommOmegaContext.mulOpt,
                CommOmegaContext.mulLeft, hq₂_subst, CommOmegaContext.opWrap]
            · simp [CommOmegaBiContext.rightHole, CommOmegaContext.mulOpt,
                CommOmegaContext.mulLeft, hq₁_subst, CommOmegaContext.opWrap]
          · subst hr₁; subst hr₂
            refine Or.inl ⟨.prod none (.opWrap θ₁ idx₁ others₁ inner₁)
              (.opWrap θ₂ idx₂ others₂ inner₂), ?_, ?_⟩
            · simp [CommOmegaBiContext.leftHole, CommOmegaContext.mulOpt,
                CommOmegaContext.mulLeft, hq₂_subst, CommOmegaContext.opWrap]
            · simp [CommOmegaBiContext.rightHole, CommOmegaContext.mulOpt,
                CommOmegaContext.mulLeft, hq₁_subst, CommOmegaContext.opWrap]

end PaperLib.CommOmega
