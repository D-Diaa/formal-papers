module

public import PaperLib.GroupTheory.Semigroup.Presentation
public import PaperLib.GroupTheory.Semigroup.Stability
public import Mathlib.Algebra.FreeMonoid.FreeSemigroup

/-!
# Reidemeister–Schreier Rewriting for Maximal Subgroups of Presented Semigroups

This module formalizes **Ruškuc's Reidemeister–Schreier rewriting theorem**
for maximal subgroups $H_{e_0}$ of positively presented semigroups
$S = \langle X \mid R \rangle$ (`PresentedSemigroup R`):

1. **Partial right action (`Semigroup.ruskucAct`)**: right multiplication by $S^1$ on an indexing
   `rep : J → S` of the $\mathcal{L}$-classes within $R_{e_0}$.
2. **Schreier systems and inverse representatives (`PresentedSemigroup.IsSchreierSystem`,
   `PresentedSemigroup.IsSchreierInv`, `PresentedSemigroup.exists_isSchreierInv`)**:
   prefix-closed words $r_j \in X^*$ reaching each $j \in J$ from $j_0$, with return words $r'_j$.
3. **Rewriting alphabet, map, and relators (`PresentedSemigroup.RuskucGen`,
   `PresentedSemigroup.ruskucRewrite`, `PresentedSemigroup.ruskucRels`)**: generators $[j, x]$,
   inductive word rewriting $\phi(j, w)$, and Schreier-tree and rewritten semigroup relators.
4. **Isomorphism theorem (`PresentedSemigroup.maximalSubgroupMulEquivRuskuc`)**:
   `IdempotentPoset.MaximalSubgroup e₀ ≃* PresentedGroup (ruskucRels ...)`.

## Main declarations

- `Semigroup.ruskucAct`, `Semigroup.ruskucAct_one`, `Semigroup.ruskucAct_mul`.
- `PresentedSemigroup.evalWord`, `PresentedSemigroup.IsSchreierSystem`,
  `PresentedSemigroup.IsSchreierInv`, `PresentedSemigroup.exists_isSchreierInv`.
- `PresentedSemigroup.RuskucGen`, `PresentedSemigroup.ruskucRewrite`,
  `PresentedSemigroup.ruskucRewrite_mul`, `PresentedSemigroup.ruskucRels`.
- `PresentedSemigroup.maximalSubgroupMulEquivRuskuc`,
  `PresentedSemigroup.maximalSubgroupMulEquivRuskuc_symm_apply_of`,
  `PresentedSemigroup.maximalSubgroupMulEquivRuskuc_apply_mk`.
-/

@[expose] public section

universe u v

/-! ### 1. Partial Right Action on $\mathcal{H}$-Classes within an $\mathcal{R}$-Class -/

namespace Semigroup

section RuskucAction

variable {S : Type u} [Semigroup S]

@[simp, grind =] lemma mulWithOneRight_one (x : S) : mulWithOneRight x 1 = x := rfl

@[simp, grind =] lemma mulWithOneRight_coe (x s : S) : mulWithOneRight x ↑s = x * s := rfl

@[simp, grind =]
lemma mulWithOneRight_mul (x : S) (u v : WithOne S) :
    mulWithOneRight x (u * v) = mulWithOneRight (mulWithOneRight x u) v :=
  WithOne.coe_inj.mp (by simp only [coe_mulWithOneRight, mul_assoc])

/-- Partial right action of `WithOne S` on an index type `J` of the $\mathcal{L}$-classes
contained in `greenRClass e₀`. Returns `none` when `mulWithOneRight (rep j) s ∉ greenRClass e₀`,
and `some k` when `mulWithOneRight (rep j) s` lies in `greenRClass e₀ ∩ greenLClass (rep k)`. -/
noncomputable def ruskucAct (e₀ : S) {J : Type v} (rep : J → S)
    (hsurj : ∀ a, GreenR a e₀ → ∃ j, GreenL a (rep j)) (j : J) (s : WithOne S) : Option J := by
  classical
  exact if h : mulWithOneRight (rep j) s ∈ greenRClass e₀
    then some (Classical.choose (hsurj _ h)) else none

lemma ruskucAct_def (e₀ : S) {J : Type v} (rep : J → S)
    (hsurj : ∀ a, GreenR a e₀ → ∃ j, GreenL a (rep j)) (j : J) (s : WithOne S) :
    ruskucAct e₀ rep hsurj j s =
      @dite _ (mulWithOneRight (rep j) s ∈ greenRClass e₀) (Classical.propDecidable _)
        (fun h ↦ some (Classical.choose (hsurj _ h))) (fun _ ↦ none) := rfl

@[grind =]
theorem ruskucAct_eq_some_iff {e₀ : S} {J : Type v} {rep : J → S}
    (hinj : ∀ j k, GreenL (rep j) (rep k) → j = k)
    {hsurj : ∀ a, GreenR a e₀ → ∃ j, GreenL a (rep j)} {j k : J} {s : WithOne S} :
    ruskucAct e₀ rep hsurj j s = some k ↔
      mulWithOneRight (rep j) s ∈ greenRClass e₀ ∧
        GreenL (mulWithOneRight (rep j) s) (rep k) := by
  classical
  rw [ruskucAct_def]; split_ifs with h
  · exact ⟨fun hEq ↦ ⟨h, Option.some.inj hEq ▸ Classical.choose_spec (hsurj _ h)⟩,
      fun ⟨_, hk⟩ ↦ congrArg some (hinj _ _ ((Classical.choose_spec (hsurj _ h)).symm.trans hk))⟩
  · exact ⟨False.elim, fun ⟨hm, _⟩ ↦ (h hm).elim⟩

@[simp, grind =]
theorem ruskucAct_eq_none_iff {e₀ : S} {J : Type v} {rep : J → S}
    {hsurj : ∀ a, GreenR a e₀ → ∃ j, GreenL a (rep j)} {j : J} {s : WithOne S} :
    ruskucAct e₀ rep hsurj j s = none ↔ mulWithOneRight (rep j) s ∉ greenRClass e₀ := by
  classical
  rw [ruskucAct_def]; split_ifs with h
  · exact ⟨False.elim, fun hn ↦ (hn h).elim⟩
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩

theorem ruskucAct_ne_none_iff {e₀ : S} {J : Type v} {rep : J → S}
    {hsurj : ∀ a, GreenR a e₀ → ∃ j, GreenL a (rep j)} {j : J} {s : WithOne S} :
    ruskucAct e₀ rep hsurj j s ≠ none ↔ mulWithOneRight (rep j) s ∈ greenRClass e₀ :=
  (not_congr ruskucAct_eq_none_iff).trans not_not

/-- The identity `1 : WithOne S` acts trivially under `Semigroup.ruskucAct`. -/
@[grind =]
theorem ruskucAct_one (e₀ : S) {J : Type v} (rep : J → S)
    (hrep : ∀ j, GreenR (rep j) e₀) (hinj : ∀ j k, GreenL (rep j) (rep k) → j = k)
    (hsurj : ∀ a, GreenR a e₀ → ∃ j, GreenL a (rep j)) (j : J) :
    ruskucAct e₀ rep hsurj j 1 = some j :=
  (ruskucAct_eq_some_iff hinj).mpr
    ⟨by simpa only [mulWithOneRight_one, mem_greenRClass_iff] using hrep j,
      by simpa only [mulWithOneRight_one] using GreenL.refl (rep j)⟩

private lemma greenL_mulWithOneRight {a b : S} (h : GreenL a b) (t : WithOne S) :
    GreenL (mulWithOneRight a t) (mulWithOneRight b t) :=
  WithOne.cases_on t h fun u ↦ h.mul_right u

private lemma greenR_mulWithOneRight_iff_of_greenL {e₀ x y : S}
    (hxy : GreenL x y) (hx : GreenR x e₀) (hy : GreenR y e₀) (t : WithOne S) :
    GreenR (mulWithOneRight x t) e₀ ↔ GreenR (mulWithOneRight y t) e₀ := by
  have hdir : ∀ {a b : S}, GreenL a b → GreenR a e₀ → GreenR b e₀ →
      GreenR (mulWithOneRight a t) e₀ → GreenR (mulWithOneRight b t) e₀ := by
    intro a b hab ha hb hRt
    obtain ⟨p, hp⟩ := hab.2
    have hRa : GreenR (mulWithOneRight a t) a := hRt.trans ha.symm
    refine GreenR.trans (WithOne.cases_on p (fun hp1 ↦ ?_) (fun u hpcoe ↦ ?_) hp) hb
    · simpa only [WithOne.coe_inj.mp ((one_mul _).symm.trans hp1)] using hRa
    · have hua : u * a = b := WithOne.coe_inj.mp ((WithOne.coe_mul u a).trans hpcoe)
      have hmul : u * mulWithOneRight a t = mulWithOneRight b t := WithOne.coe_inj.mp (by
        rw [WithOne.coe_mul, coe_mulWithOneRight, coe_mulWithOneRight, ← mul_assoc,
          ← WithOne.coe_mul, hua])
      simpa only [hmul, hua] using hRa.mul_left u
  exact ⟨hdir hxy hx hy, hdir hxy.symm hy hx⟩

/-- `Semigroup.ruskucAct` is a partial right monoid action of `WithOne S` on `J`. -/
theorem ruskucAct_mul (e₀ : S) {J : Type v} (rep : J → S)
    (hrep : ∀ j, GreenR (rep j) e₀) (hinj : ∀ j k, GreenL (rep j) (rep k) → j = k)
    (hsurj : ∀ a, GreenR a e₀ → ∃ j, GreenL a (rep j)) (j : J) (s t : WithOne S) :
    ruskucAct e₀ rep hsurj j (s * t) =
      (ruskucAct e₀ rep hsurj j s).bind (fun k ↦ ruskucAct e₀ rep hsurj k t) := by
  cases hjs : ruskucAct e₀ rep hsurj j s with
  | none =>
    simp only [Option.bind_none]
    exact ruskucAct_eq_none_iff.mpr fun hst ↦ (ruskucAct_eq_none_iff.mp hjs)
      (mem_greenRClass_iff.mpr
        ⟨GreenRLE.trans ⟨s, (coe_mulWithOneRight (rep j) s).symm⟩ (hrep j).1,
          (mem_greenRClass_iff.mp hst).2.trans
            ⟨t, by rw [← coe_mulWithOneRight, ← mulWithOneRight_mul]⟩⟩)
  | some k =>
    simp only [Option.bind_some]
    obtain ⟨hRx, hLx⟩ := (ruskucAct_eq_some_iff hinj).mp hjs
    have hRiff := greenR_mulWithOneRight_iff_of_greenL hLx (mem_greenRClass_iff.mp hRx) (hrep k) t
    cases hkt : ruskucAct e₀ rep hsurj k t with
    | none =>
      exact ruskucAct_eq_none_iff.mpr fun hst ↦ (ruskucAct_eq_none_iff.mp hkt)
        (mem_greenRClass_iff.mpr
          (hRiff.mp (by simpa only [mulWithOneRight_mul, mem_greenRClass_iff] using hst)))
    | some m =>
      obtain ⟨hRkt, hLkt⟩ := (ruskucAct_eq_some_iff hinj).mp hkt
      exact (ruskucAct_eq_some_iff hinj).mpr
        ⟨by rw [mulWithOneRight_mul, mem_greenRClass_iff]
            exact hRiff.mpr (mem_greenRClass_iff.mp hRkt),
          by rw [mulWithOneRight_mul]; exact (greenL_mulWithOneRight hLx t).trans hLkt⟩

lemma ruskucAct_mul_ne_none_left {e₀ : S} {J : Type v} {rep : J → S}
    (hrep : ∀ j, GreenR (rep j) e₀) (hinj : ∀ j k, GreenL (rep j) (rep k) → j = k)
    {hsurj : ∀ a, GreenR a e₀ → ∃ j, GreenL a (rep j)} {j : J} {s t : WithOne S}
    (h : ruskucAct e₀ rep hsurj j (s * t) ≠ none) : ruskucAct e₀ rep hsurj j s ≠ none :=
  fun hs ↦ h (by rw [ruskucAct_mul e₀ rep hrep hinj hsurj, hs, Option.bind_none])

lemma ruskucAct_mul_eq_some {e₀ : S} {J : Type v} {rep : J → S}
    (hrep : ∀ j, GreenR (rep j) e₀) (hinj : ∀ j k, GreenL (rep j) (rep k) → j = k)
    {hsurj : ∀ a, GreenR a e₀ → ∃ j, GreenL a (rep j)} {j k : J} {s t : WithOne S}
    (h : ruskucAct e₀ rep hsurj j s = some k) :
    ruskucAct e₀ rep hsurj j (s * t) = ruskucAct e₀ rep hsurj k t := by
  rw [ruskucAct_mul e₀ rep hrep hinj hsurj, h, Option.bind_some]

end RuskucAction

end Semigroup

/-! ### 2. Word Evaluation, Schreier Systems, and Inverse Representatives -/

namespace PresentedSemigroup

open Semigroup

section Schreier

variable {X : Type u}

/-- Evaluation of a word in `FreeMonoid X` into `WithOne (PresentedSemigroup R)`. -/
def evalWord (R : Set (FreeSemigroup X × FreeSemigroup X)) :
    FreeMonoid X →* WithOne (PresentedSemigroup R) :=
  FreeMonoid.lift (fun x ↦ (of R x : WithOne (PresentedSemigroup R)))

lemma evalWord_def (R : Set (FreeSemigroup X × FreeSemigroup X)) :
    evalWord R = FreeMonoid.lift (fun x ↦ (of R x : WithOne (PresentedSemigroup R))) := rfl

@[simp, grind =] lemma evalWord_of (R : Set (FreeSemigroup X × FreeSemigroup X)) (x : X) :
    evalWord R (FreeMonoid.of x) = ↑(of R x) := rfl

@[simp, grind =]
lemma evalWord_toFreeMonoid (R : Set (FreeSemigroup X × FreeSemigroup X)) (w : FreeSemigroup X) :
    evalWord R (FreeSemigroup.toFreeMonoid w) = ↑(mk R w) :=
  DFunLike.congr_fun (by ext x; rfl :
    (evalWord R).toMulHom.comp FreeSemigroup.toFreeMonoid = WithOne.coeMulHom.comp (mk R)) w

private lemma exists_toFreeMonoid_mul (w₀ : FreeSemigroup X) (m : FreeMonoid X) :
    ∃ w : FreeSemigroup X, FreeSemigroup.toFreeMonoid w = FreeSemigroup.toFreeMonoid w₀ * m :=
  (FreeSemigroup.eq_one_or_toFreeMonoid m).elim
    (fun h ↦ ⟨w₀, h ▸ (mul_one _).symm⟩) (fun ⟨w', h⟩ ↦ ⟨w₀ * w', h ▸ map_mul _ _ _⟩)

variable {R : Set (FreeSemigroup X × FreeSemigroup X)}

/-- A family `r : J → FreeMonoid X` is a *Schreier system* for `e₀` and `rep` rooted at `j₀` if
`r j₀ = 1`, `{r j | j : J}` is prefix-closed in `FreeMonoid X`, and `j₀ • (r j) = j` for every
`j : J`. -/
def IsSchreierSystem (e₀ : IdempotentPoset (PresentedSemigroup R))
    {J : Type v} (j₀ : J) (rep : J → PresentedSemigroup R)
    (hsurj : ∀ a, GreenR a e₀.val → ∃ j, GreenL a (rep j)) (r : J → FreeMonoid X) : Prop :=
  r j₀ = 1 ∧ (∀ j u v, r j = u * v → ∃ k, r k = u) ∧
  (∀ j, ruskucAct e₀.val rep hsurj j₀ (evalWord R (r j)) = some j)

@[simp, grind =]
theorem isSchreierSystem_iff {e₀ : IdempotentPoset (PresentedSemigroup R)}
    {J : Type v} {j₀ : J} {rep : J → PresentedSemigroup R}
    {hsurj : ∀ a, GreenR a e₀.val → ∃ j, GreenL a (rep j)} {r : J → FreeMonoid X} :
    IsSchreierSystem e₀ j₀ rep hsurj r ↔ r j₀ = 1 ∧ (∀ j u v, r j = u * v → ∃ k, r k = u) ∧
      (∀ j, ruskucAct e₀.val rep hsurj j₀ (evalWord R (r j)) = some j) := Iff.rfl

/-- A family `r' : J → FreeMonoid X` consists of *inverse representatives* for
`r : J → FreeMonoid X` if `r j * r' j` fixes every element of $H_{e_0}$ on the right and
`r' j * r j` fixes every element of $R_{e_0} \cap L_{\mathrm{rep}(j)}$ on the right. -/
def IsSchreierInv (e₀ : IdempotentPoset (PresentedSemigroup R))
    {J : Type v} (rep : J → PresentedSemigroup R) (r r' : J → FreeMonoid X) : Prop :=
  (∀ j, ∀ a ∈ greenHClass e₀.val,
    (a : WithOne (PresentedSemigroup R)) * evalWord R (r j) * evalWord R (r' j) = a) ∧
  (∀ j, ∀ b ∈ greenRClass e₀.val ∩ greenLClass (rep j),
    (b : WithOne (PresentedSemigroup R)) * evalWord R (r' j) * evalWord R (r j) = b)

@[simp, grind =]
theorem isSchreierInv_iff {e₀ : IdempotentPoset (PresentedSemigroup R)}
    {J : Type v} {rep : J → PresentedSemigroup R} {r r' : J → FreeMonoid X} :
    IsSchreierInv e₀ rep r r' ↔
      (∀ j, ∀ a ∈ greenHClass e₀.val,
        (a : WithOne (PresentedSemigroup R)) * evalWord R (r j) * evalWord R (r' j) = a) ∧
      (∀ j, ∀ b ∈ greenRClass e₀.val ∩ greenLClass (rep j),
        (b : WithOne (PresentedSemigroup R)) * evalWord R (r' j) * evalWord R (r j) = b) := Iff.rfl

/-- Every family `r : J → FreeMonoid X` reaching each `rep j` from `j₀` admits a family of
inverse representatives `r' : J → FreeMonoid X`. -/
theorem exists_isSchreierInv (e₀ : IdempotentPoset (PresentedSemigroup R))
    {J : Type v} (j₀ : J) (rep : J → PresentedSemigroup R)
    (hinj : ∀ j k, GreenL (rep j) (rep k) → j = k)
    (hsurj : ∀ a, GreenR a e₀.val → ∃ j, GreenL a (rep j)) (hj₀ : rep j₀ = e₀.val)
    {r : J → FreeMonoid X}
    (hr : ∀ j, ruskucAct e₀.val rep hsurj j₀ (evalWord R (r j)) = some j) :
    ∃ r' : J → FreeMonoid X, IsSchreierInv e₀ rep r r' := by
  have hex : ∀ j : J, ∃ w' : FreeMonoid X,
      (∀ a ∈ greenHClass e₀.val,
        (a : WithOne (PresentedSemigroup R)) * evalWord R (r j) * evalWord R w' = a) ∧
      (∀ b ∈ greenRClass e₀.val ∩ greenLClass (rep j),
        (b : WithOne (PresentedSemigroup R)) * evalWord R w' * evalWord R (r j) = b) := fun j ↦ by
    obtain ⟨hRx, hLx⟩ := (ruskucAct_eq_some_iff hinj).mp (hr j)
    let x := mulWithOneRight (rep j₀) (evalWord R (r j))
    have hx_eq : (x : WithOne (PresentedSemigroup R)) = ↑e₀.val * evalWord R (r j) := by
      rw [coe_mulWithOneRight, hj₀]
    obtain ⟨v, hv⟩ := (mem_greenRClass_iff.mp hRx).2
    obtain ⟨w', hw'⟩ : ∃ w' : FreeMonoid X, evalWord R w' = v := WithOne.cases_on v ⟨1, rfl⟩
      fun s ↦ let ⟨w, hw⟩ := surjective_mk R s
        ⟨FreeSemigroup.toFreeMonoid w, hw ▸ evalWord_toFreeMonoid R w⟩
    refine ⟨w', fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hae : (a : WithOne (PresentedSemigroup R)) * ↑e₀.val = a := by
        rw [← WithOne.coe_mul, e₀.isIdempotent.mul_eq_left_of_greenLLE ha.greenL.1]
      rw [hw', show ↑a * evalWord R (r j) * v = ↑a * (↑x * v) by
        rw [hx_eq, ← mul_assoc, ← mul_assoc]; congr 1; rw [hae], hv, hae]
    · obtain ⟨t, ht⟩ := ((mem_greenLClass_iff.mp hb.2).trans hLx.symm).1
      rw [hw', show ↑b * v * evalWord R (r j) = t * (↑x * v) * evalWord R (r j) by
        rw [← ht]; simp only [mul_assoc]; rfl, hv, mul_assoc, ← hx_eq, ht]
  choose r' hr' using hex
  exact ⟨r', ⟨fun j ↦ (hr' j).1, fun j ↦ (hr' j).2⟩⟩

end Schreier

/-! ### 3. Rewriting Alphabet, Rewriting Map, and Defining Relators -/

section Rewriting

open FreeSemigroup (toFreeMonoid)

variable {X : Type u} {R : Set (FreeSemigroup X × FreeSemigroup X)}

/-- The Ruškuc rewriting alphabet `{(j, x) ∈ J × X | j • x ≠ none}`. -/
abbrev RuskucGen (e₀ : IdempotentPoset (PresentedSemigroup R))
    {J : Type v} (rep : J → PresentedSemigroup R)
    (hsurj : ∀ a, GreenR a e₀.val → ∃ j, GreenL a (rep j)) : Type (max u v) :=
  { p : J × X //
    ruskucAct e₀.val rep hsurj p.1 (of R p.2 : WithOne (PresentedSemigroup R)) ≠ none }

section Rewrite

variable (e₀ : IdempotentPoset (PresentedSemigroup R)) {J : Type v}
  (rep : J → PresentedSemigroup R)
  (hrep : ∀ j, GreenR (rep j) e₀.val) (hinj : ∀ j k, GreenL (rep j) (rep k) → j = k)
  (hsurj : ∀ a, GreenR a e₀.val → ∃ j, GreenL a (rep j))

/-- Inductive Reidemeister–Schreier rewriting map `φ(j, w)` into
`FreeGroup (RuskucGen ...)` for `w : FreeMonoid X` satisfying `j • w ≠ none`. -/
noncomputable def ruskucRewrite (j : J) (w : FreeMonoid X)
    (hw : ruskucAct e₀.val rep hsurj j (evalWord R w) ≠ none) :
    FreeGroup (RuskucGen e₀ rep hsurj) :=
  FreeMonoid.mulRecOn
    (motive := fun w ↦ ∀ j : J, ruskucAct e₀.val rep hsurj j (evalWord R w) ≠ none →
      FreeGroup (RuskucGen e₀ rep hsurj))
    w (fun _ _ ↦ 1)
    (fun x xs ih j h ↦
      have hmul : ruskucAct e₀.val rep hsurj j (↑(of R x) * evalWord R xs) ≠ none := by
        simpa only [map_mul, evalWord_of] using h
      have hx := ruskucAct_mul_ne_none_left hrep hinj hmul
      let k := (ruskucAct e₀.val rep hsurj j ↑(of R x)).get (Option.isSome_iff_ne_none.mpr hx)
      FreeGroup.of ⟨(j, x), hx⟩ * ih k (by
        rw [← ruskucAct_mul_eq_some hrep hinj (Option.some_get _).symm]; exact hmul))
    j hw

@[simp, grind =] lemma ruskucRewrite_one (j : J)
    (h : ruskucAct e₀.val rep hsurj j (evalWord R 1) ≠ none) :
    ruskucRewrite e₀ rep hrep hinj hsurj j 1 h = 1 := rfl

lemma ruskucRewrite_of_mul (j : J) (x : X) (w : FreeMonoid X)
    (hxw : ruskucAct e₀.val rep hsurj j (evalWord R (FreeMonoid.of x * w)) ≠ none)
    (hx : ruskucAct e₀.val rep hsurj j ↑(of R x) ≠ none)
    {k : J} (hk : ruskucAct e₀.val rep hsurj j ↑(of R x) = some k)
    (hw : ruskucAct e₀.val rep hsurj k (evalWord R w) ≠ none) :
    ruskucRewrite e₀ rep hrep hinj hsurj j (FreeMonoid.of x * w) hxw =
      FreeGroup.of ⟨(j, x), hx⟩ * ruskucRewrite e₀ rep hrep hinj hsurj k w hw := by
  have hk_get : (ruskucAct e₀.val rep hsurj j ↑(of R x)).get
      (Option.isSome_iff_ne_none.mpr hx) = k := Option.some.inj ((Option.some_get _).trans hk)
  subst hk_get; dsimp only [ruskucRewrite]; rw [FreeMonoid.mulRecOn_of_mul]

@[simp, grind =] lemma ruskucRewrite_of (j : J) (x : X)
    (hx : ruskucAct e₀.val rep hsurj j (evalWord R (FreeMonoid.of x)) ≠ none) :
    ruskucRewrite e₀ rep hrep hinj hsurj j (FreeMonoid.of x) hx = FreeGroup.of ⟨(j, x), hx⟩ := by
  have h1 := ruskucRewrite_of_mul e₀ rep hrep hinj hsurj j x 1 (by simpa only [mul_one] using hx)
    hx (Option.some_get (Option.isSome_iff_ne_none.mpr hx)).symm
    (by simp only [map_one, ruskucAct_one e₀.val rep hrep hinj hsurj, ne_eq, reduceCtorEq,
      not_false_eq_true])
  simpa only [mul_one, ruskucRewrite_one] using h1

/-- Rewriting respects word concatenation: `φ(j, u * v) = φ(j, u) * φ(j • u, v)`. -/
theorem ruskucRewrite_mul (j : J) (u v : FreeMonoid X)
    (huv : ruskucAct e₀.val rep hsurj j (evalWord R (u * v)) ≠ none)
    (hu : ruskucAct e₀.val rep hsurj j (evalWord R u) ≠ none)
    {k : J} (hk : ruskucAct e₀.val rep hsurj j (evalWord R u) = some k)
    (hv : ruskucAct e₀.val rep hsurj k (evalWord R v) ≠ none) :
    ruskucRewrite e₀ rep hrep hinj hsurj j (u * v) huv =
      ruskucRewrite e₀ rep hrep hinj hsurj j u hu *
        ruskucRewrite e₀ rep hrep hinj hsurj k v hv := by
  induction u using FreeMonoid.inductionOn' generalizing j with
  | one =>
    have hkj := Option.some.inj ((ruskucAct_one e₀.val rep hrep hinj hsurj j).symm.trans hk)
    subst hkj; simp only [one_mul, ruskucRewrite_one]
  | of_mul x u' ih =>
    have hx := ruskucAct_mul_ne_none_left hrep hinj (by simpa only [map_mul, evalWord_of] using hu)
    let j₁ := (ruskucAct e₀.val rep hsurj j ↑(of R x)).get (Option.isSome_iff_ne_none.mpr hx)
    have hj₁ : ruskucAct e₀.val rep hsurj j ↑(of R x) = some j₁ := (Option.some_get _).symm
    have hu' : ruskucAct e₀.val rep hsurj j₁ (evalWord R u') ≠ none := by
      rw [← ruskucAct_mul_eq_some hrep hinj hj₁]; simpa only [map_mul, evalWord_of] using hu
    have hk' : ruskucAct e₀.val rep hsurj j₁ (evalWord R u') = some k := by
      rwa [← ruskucAct_mul_eq_some hrep hinj hj₁, ← evalWord_of, ← map_mul]
    have hu'v : ruskucAct e₀.val rep hsurj j₁ (evalWord R (u' * v)) ≠ none := by
      rwa [← ruskucAct_mul_eq_some hrep hinj hj₁, ← evalWord_of, ← map_mul, ← mul_assoc]
    rw [show ruskucRewrite e₀ rep hrep hinj hsurj j ((FreeMonoid.of x * u') * v) huv =
        ruskucRewrite e₀ rep hrep hinj hsurj j (FreeMonoid.of x * (u' * v))
          (by simpa only [mul_assoc] using huv) from by congr 1,
      ruskucRewrite_of_mul e₀ rep hrep hinj hsurj j x (u' * v) _ hx hj₁ hu'v,
      ih j₁ hu'v hu' hk', ← mul_assoc,
      ← ruskucRewrite_of_mul e₀ rep hrep hinj hsurj j x u' hu hx hj₁ hu']

/-- Defining relators in `FreeGroup (RuskucGen ...)` for Ruškuc's presentation of the maximal
subgroup $H_{e_0}$, consisting of Schreier tree relators `[j, x]` when `r j * of x = r (j • x)`
and rewritten semigroup relations `φ(j, u) * (φ(j, v))⁻¹` for `(u, v) ∈ R`. -/
def ruskucRels (r : J → FreeMonoid X) : Set (FreeGroup (RuskucGen e₀ rep hsurj)) :=
  { g | (∃ j x hx k,
      ruskucAct e₀.val rep hsurj j (of R x : WithOne (PresentedSemigroup R)) = some k ∧
      r j * FreeMonoid.of x = r k ∧ g = FreeGroup.of ⟨(j, x), hx⟩) ∨
    (∃ j u v, (u, v) ∈ R ∧
      ∃ (hu : ruskucAct e₀.val rep hsurj j (evalWord R (toFreeMonoid u)) ≠ none)
        (hv : ruskucAct e₀.val rep hsurj j (evalWord R (toFreeMonoid v)) ≠ none),
        g = ruskucRewrite e₀ rep hrep hinj hsurj j (toFreeMonoid u) hu *
          (ruskucRewrite e₀ rep hrep hinj hsurj j (toFreeMonoid v) hv)⁻¹) }

lemma ruskucRels_def (r : J → FreeMonoid X) :
    ruskucRels e₀ rep hrep hinj hsurj r =
      { g | (∃ j x hx k,
          ruskucAct e₀.val rep hsurj j (of R x : WithOne (PresentedSemigroup R)) = some k ∧
          r j * FreeMonoid.of x = r k ∧ g = FreeGroup.of ⟨(j, x), hx⟩) ∨
        (∃ j u v, (u, v) ∈ R ∧
          ∃ (hu : ruskucAct e₀.val rep hsurj j (evalWord R (toFreeMonoid u)) ≠ none)
            (hv : ruskucAct e₀.val rep hsurj j (evalWord R (toFreeMonoid v)) ≠ none),
            g = ruskucRewrite e₀ rep hrep hinj hsurj j (toFreeMonoid u) hu *
              (ruskucRewrite e₀ rep hrep hinj hsurj j (toFreeMonoid v) hv)⁻¹) } := rfl

end Rewrite

@[grind =]
theorem mem_ruskucRels_iff {e₀ : IdempotentPoset (PresentedSemigroup R)}
    {J : Type v} {rep : J → PresentedSemigroup R}
    {hrep : ∀ j, GreenR (rep j) e₀.val} {hinj : ∀ j k, GreenL (rep j) (rep k) → j = k}
    {hsurj : ∀ a, GreenR a e₀.val → ∃ j, GreenL a (rep j)}
    {r : J → FreeMonoid X} {g : FreeGroup (RuskucGen e₀ rep hsurj)} :
    g ∈ ruskucRels e₀ rep hrep hinj hsurj r ↔
      (∃ j x hx k,
        ruskucAct e₀.val rep hsurj j (of R x : WithOne (PresentedSemigroup R)) = some k ∧
        r j * FreeMonoid.of x = r k ∧ g = FreeGroup.of ⟨(j, x), hx⟩) ∨
      (∃ j u v, (u, v) ∈ R ∧
        ∃ (hu : ruskucAct e₀.val rep hsurj j (evalWord R (toFreeMonoid u)) ≠ none)
          (hv : ruskucAct e₀.val rep hsurj j (evalWord R (toFreeMonoid v)) ≠ none),
          g = ruskucRewrite e₀ rep hrep hinj hsurj j (toFreeMonoid u) hu *
            (ruskucRewrite e₀ rep hrep hinj hsurj j (toFreeMonoid v) hv)⁻¹) := Iff.rfl

end Rewriting

/-! ### 4. Ruškuc's Presentation Theorem -/

section PresentationTheorem

open FreeSemigroup (toFreeMonoid)
open IdempotentPoset (MaximalSubgroup)

section ConAndBackward

variable {X : Type u} {R : Set (FreeSemigroup X × FreeSemigroup X)}
  (e₀ : IdempotentPoset (PresentedSemigroup R)) {J : Type v}
  (rep : J → PresentedSemigroup R)
  (hrep : ∀ j, GreenR (rep j) e₀.val) (hinj : ∀ j k, GreenL (rep j) (rep k) → j = k)
  (hsurj : ∀ a, GreenR a e₀.val → ∃ j, GreenL a (rep j)) (r : J → FreeMonoid X)

include hinj

local notation "act" => ruskucAct e₀.val rep hsurj
local notation "rwf" => ruskucRewrite e₀ rep hrep hinj hsurj
local notation "rels" => ruskucRels e₀ rep hrep hinj hsurj r
local notation "rw_mul" => ruskucRewrite_mul e₀ rep hrep hinj hsurj

private lemma mk_ruskucRewrite_eq_of_con {u v : FreeSemigroup X}
    (hcon : SemigroupPresentation.con R u v) :
    ∀ (j : J) (hu : act j (evalWord R (toFreeMonoid u)) ≠ none)
      (hv : act j (evalWord R (toFreeMonoid v)) ≠ none),
      PresentedGroup.mk rels (rwf j (toFreeMonoid u) hu) =
        PresentedGroup.mk rels (rwf j (toFreeMonoid v) hv) := by
  induction hcon with
  | of u v huv => exact fun j hu hv ↦
      PresentedGroup.mk_eq_mk_of_mul_inv_mem (Or.inr ⟨j, u, v, huv, hu, hv, rfl⟩)
  | refl _ => intro _ _ _; rfl
  | symm _ ih => exact fun j hu hv ↦ (ih j hv hu).symm
  | @trans x y z hxy _ ih1 ih2 =>
    intro j hx hz
    have hy : act j (evalWord R (toFreeMonoid y)) ≠ none := by
      simpa only [evalWord_toFreeMonoid, ← mk_eq_mk_iff.mpr hxy] using hx
    exact (ih1 j hx hy).trans (ih2 j hy hz)
  | @mul u₁ v₁ u₂ v₂ h₁ _ ih1 ih2 =>
    intro j hu hv
    have heq₁ : evalWord R (toFreeMonoid u₁) = evalWord R (toFreeMonoid v₁) := by
      simp only [evalWord_toFreeMonoid, mk_eq_mk_iff.mpr h₁]
    have hu₁ := ruskucAct_mul_ne_none_left hrep hinj (by simpa only [map_mul] using hu)
    let k := (act j (evalWord R (toFreeMonoid u₁))).get (Option.isSome_iff_ne_none.mpr hu₁)
    have hk_u : act j (evalWord R (toFreeMonoid u₁)) = some k := (Option.some_get _).symm
    have hu₂ : act k (evalWord R (toFreeMonoid u₂)) ≠ none := by
      rw [← ruskucAct_mul_eq_some hrep hinj hk_u]; simpa only [map_mul] using hu
    have hv₂ : act k (evalWord R (toFreeMonoid v₂)) ≠ none := by
      rw [← ruskucAct_mul_eq_some hrep hinj (heq₁ ▸ hk_u)]; simpa only [map_mul] using hv
    rw [show rwf j (toFreeMonoid (u₁ * u₂)) hu =
          rwf j (toFreeMonoid u₁) hu₁ * rwf k (toFreeMonoid u₂) hu₂ from by
        simpa only [map_mul] using rw_mul j _ _ (by simpa only [map_mul] using hu) hu₁ hk_u hu₂,
      show rwf j (toFreeMonoid (v₁ * v₂)) hv =
          rwf j (toFreeMonoid v₁) (heq₁ ▸ hu₁) * rwf k (toFreeMonoid v₂) hv₂ from by
        simpa only [map_mul] using rw_mul j _ _
          (by simpa only [map_mul] using hv) (heq₁ ▸ hu₁) (heq₁ ▸ hk_u) hv₂,
      map_mul, map_mul, ih1 j hu₁ (heq₁ ▸ hu₁), ih2 k hu₂ hv₂]

local notation "mk_con" => mk_ruskucRewrite_eq_of_con e₀ rep hrep hinj hsurj r

private lemma ruskucAct_j₀_of_mem_greenHClass (j₀ : J) (hj₀ : rep j₀ = e₀.val)
    (a : PresentedSemigroup R) (ha : a ∈ greenHClass e₀.val) : act j₀ ↑a = some j₀ :=
  (ruskucAct_eq_some_iff hinj).mpr
    ⟨by simpa only [mulWithOneRight_coe, hj₀,
          e₀.isIdempotent.mul_eq_right_of_greenRLE ha.greenR.1,
          mem_greenRClass_iff] using ha.greenR,
      by simpa only [mulWithOneRight_coe, hj₀,
          e₀.isIdempotent.mul_eq_right_of_greenRLE ha.greenR.1] using ha.greenL⟩

local notation "act_j₀" => ruskucAct_j₀_of_mem_greenHClass e₀ rep hinj hsurj

private lemma ruskucAct_choose_mk_eq_some (j₀ : J) (hj₀ : rep j₀ = e₀.val)
    (a : MaximalSubgroup e₀) :
    act j₀ (evalWord R (toFreeMonoid (Classical.choose (surjective_mk R a.val)))) = some j₀ := by
  rw [evalWord_toFreeMonoid, Classical.choose_spec (surjective_mk R a.val)]
  exact ruskucAct_j₀_of_mem_greenHClass e₀ rep hinj hsurj j₀ hj₀ a.val a.mem

local notation "act_ch" => ruskucAct_choose_mk_eq_some e₀ rep hinj hsurj

private lemma ruskucBackward_w0_eq_one (j₀ : J) (hj₀ : rep j₀ = e₀.val)
    {w₀ : FreeSemigroup X} (hw₀_mk : mk R w₀ = e₀.val)
    (hw₀ : act j₀ (evalWord R (toFreeMonoid w₀)) ≠ none) :
    PresentedGroup.mk rels (rwf j₀ (toFreeMonoid w₀) hw₀) = 1 := by
  have hw₀_act : act j₀ (evalWord R (toFreeMonoid w₀)) = some j₀ := by
    rw [evalWord_toFreeMonoid, hw₀_mk]; exact act_j₀ j₀ hj₀ _ (mem_greenHClass_self _)
  have hw₀₂ : act j₀ (evalWord R (toFreeMonoid (w₀ * w₀))) ≠ none := by
    rw [evalWord_toFreeMonoid, map_mul, hw₀_mk, e₀.isIdempotent.eq]
    exact (act_j₀ j₀ hj₀ _ (mem_greenHClass_self _)).symm ▸ Option.some_ne_none j₀
  have heq := mk_con (mk_eq_mk_iff.mp (by rw [map_mul, hw₀_mk, e₀.isIdempotent.eq])) j₀ hw₀₂ hw₀
  rw [show rwf j₀ (toFreeMonoid (w₀ * w₀)) hw₀₂ =
      rwf j₀ (toFreeMonoid w₀) hw₀ * rwf j₀ (toFreeMonoid w₀) hw₀ from by
      simpa only [map_mul] using rw_mul j₀ (toFreeMonoid w₀) (toFreeMonoid w₀)
        (by simpa only [map_mul] using hw₀₂) hw₀ hw₀_act hw₀, map_mul] at heq
  exact mul_left_cancel (by rw [mul_one]; exact heq)

private noncomputable def ruskucBackward (j₀ : J) (hj₀ : rep j₀ = e₀.val) :
    MaximalSubgroup e₀ →* PresentedGroup rels where
  toFun a := PresentedGroup.mk rels
    (rwf j₀ (toFreeMonoid (Classical.choose (surjective_mk R a.val)))
      ((act_ch j₀ hj₀ a).symm ▸ Option.some_ne_none j₀))
  map_one' := ruskucBackward_w0_eq_one e₀ rep hrep hinj hsurj r j₀ hj₀
    (Classical.choose_spec (surjective_mk R (1 : MaximalSubgroup e₀).val)) _
  map_mul' a b := by
    let wa := Classical.choose (surjective_mk R a.val)
    let wb := Classical.choose (surjective_mk R b.val)
    have hwa_act := act_ch j₀ hj₀ a
    have hwa := hwa_act.symm ▸ Option.some_ne_none j₀
    have hwb := (act_ch j₀ hj₀ b).symm ▸ Option.some_ne_none j₀
    have hwa_wb : act j₀ (evalWord R (toFreeMonoid (wa * wb))) ≠ none := by
      rw [evalWord_toFreeMonoid, map_mul, Classical.choose_spec (surjective_mk R a.val),
        Classical.choose_spec (surjective_mk R b.val)]
      exact (act_j₀ j₀ hj₀ (a * b).val (a * b).mem).symm ▸ Option.some_ne_none j₀
    have hcon := mk_eq_mk_iff.mp ((Classical.choose_spec (surjective_mk R (a * b).val)).trans
      (by rw [map_mul, Classical.choose_spec (surjective_mk R a.val),
        Classical.choose_spec (surjective_mk R b.val)]; rfl : mk R (wa * wb) = _).symm)
    rw [mk_con hcon j₀ _ hwa_wb, show rwf j₀ (toFreeMonoid (wa * wb)) hwa_wb =
      rwf j₀ (toFreeMonoid wa) hwa * rwf j₀ (toFreeMonoid wb) hwb from by
      simpa only [map_mul] using rw_mul j₀ (toFreeMonoid wa) (toFreeMonoid wb)
        (by simpa only [map_mul] using hwa_wb) hwa hwa_act hwb, map_mul]

private lemma mk_ruskucRewrite_schreier_eq_one (j₀ : J)
    (hr : IsSchreierSystem e₀ j₀ rep hsurj r) (j : J)
    (h : act j₀ (evalWord R (r j)) ≠ none) :
    PresentedGroup.mk rels (rwf j₀ (r j) h) = 1 := by
  suffices H : ∀ (n : ℕ) (j : J) (h : act j₀ (evalWord R (r j)) ≠ none),
      (r j).toList.length = n → PresentedGroup.mk rels (rwf j₀ (r j) h) = 1 from H _ j h rfl
  intro n; induction n with
  | zero =>
    intro j h hlen; have hr1 : r j = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp hlen)
    rw [show rwf j₀ (r j) h = rwf j₀ 1 (by simpa only [← hr1] using h) from by congr 1,
      ruskucRewrite_one, map_one]
  | succ m ih =>
    intro j h hlen
    obtain ⟨xs, x, hxs⟩ := (List.eq_nil_or_concat (r j).toList).resolve_left
      fun he ↦ by rw [he] at hlen; simp at hlen
    have hrux : r j = FreeMonoid.ofList xs * FreeMonoid.of x := FreeMonoid.ext (by
      simpa only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.concat_eq_append] using hxs)
    obtain ⟨k, hk⟩ := hr.2.1 j (FreeMonoid.ofList xs) (FreeMonoid.of x) hrux
    have hlenk : (r k).toList.length = m := by
      simpa only [hk, FreeMonoid.toList_ofList, hlen, List.length_concat,
        Nat.add_right_cancel_iff] using (congrArg List.length hxs).symm
    have hjk := hr.2.2 k
    have hj_act : act k (of R x : WithOne (PresentedSemigroup R)) = some j := by
      have h1 := hr.2.2 j
      rwa [hrux, ← hk, map_mul, evalWord_of, ruskucAct_mul_eq_some hrep hinj hjk] at h1
    have hx_ne : act k (evalWord R (FreeMonoid.of x)) ≠ none := by
      simpa only [evalWord_of, hj_act] using Option.some_ne_none j
    have hrux' : r j = r k * FreeMonoid.of x := hk ▸ hrux
    rw [show rwf j₀ (r j) h = rwf j₀ (r k) (hjk ▸ Option.some_ne_none k) *
        rwf k (FreeMonoid.of x) hx_ne from by
      rw [← rw_mul j₀ (r k) (FreeMonoid.of x) (by simpa only [← hrux'] using h)
        (hjk ▸ Option.some_ne_none k) hjk hx_ne]; congr 1,
      map_mul, ih k _ hlenk, one_mul, ruskucRewrite_of]
    exact PresentedGroup.one_of_mem (Or.inl ⟨k, x, hx_ne, j, hj_act, hrux'.symm, rfl⟩)

private lemma mk_ruskucRewrite_eq_backward (j₀ : J) (hj₀ : rep j₀ = e₀.val)
    (a : MaximalSubgroup e₀) (m : FreeMonoid X)
    (hm_eq : (e₀.val : WithOne (PresentedSemigroup R)) * evalWord R m = ↑a.val)
    (hm_ne : act j₀ (evalWord R m) ≠ none) :
    PresentedGroup.mk rels (rwf j₀ m hm_ne) =
      ruskucBackward e₀ rep hrep hinj hsurj r j₀ hj₀ a := by
  obtain ⟨w₀, hw₀_mk⟩ := surjective_mk R e₀.val
  obtain ⟨u, hu_eq⟩ := exists_toFreeMonoid_mul w₀ m
  have hu_mk : mk R u = a.val := WithOne.coe_inj.mp (by
    rw [← evalWord_toFreeMonoid, hu_eq, map_mul, evalWord_toFreeMonoid, hw₀_mk, hm_eq])
  have hw₀_act : act j₀ (evalWord R (toFreeMonoid w₀)) = some j₀ := by
    rw [evalWord_toFreeMonoid, hw₀_mk]; exact act_j₀ j₀ hj₀ _ (mem_greenHClass_self _)
  have hu_ne : act j₀ (evalWord R (toFreeMonoid u)) ≠ none := by
    rw [evalWord_toFreeMonoid, hu_mk]
    exact (act_j₀ j₀ hj₀ a.val a.mem).symm ▸ Option.some_ne_none j₀
  have heq := mk_con (mk_eq_mk_iff.mp (hu_mk.trans
    (Classical.choose_spec (surjective_mk R a.val)).symm)) j₀ hu_ne
    ((act_ch j₀ hj₀ a).symm ▸ Option.some_ne_none j₀)
  rwa [show rwf j₀ (toFreeMonoid u) hu_ne =
      rwf j₀ (toFreeMonoid w₀) (hw₀_act ▸ Option.some_ne_none j₀) * rwf j₀ m hm_ne from by
      rw [← rw_mul j₀ (toFreeMonoid w₀) m (by simpa only [← hu_eq] using hu_ne)
        (hw₀_act ▸ Option.some_ne_none j₀) hw₀_act hm_ne]; congr 1,
    map_mul, ruskucBackward_w0_eq_one e₀ rep hrep hinj hsurj r j₀ hj₀ hw₀_mk _, one_mul] at heq

end ConAndBackward

section ForwardAndEquiv

variable {X : Type u} {R : Set (FreeSemigroup X × FreeSemigroup X)}
  (e₀ : IdempotentPoset (PresentedSemigroup R)) {J : Type v}
  (j₀ : J) (rep : J → PresentedSemigroup R)
  (hrep : ∀ j, GreenR (rep j) e₀.val) (hinj : ∀ j k, GreenL (rep j) (rep k) → j = k)
  (hsurj : ∀ a, GreenR a e₀.val → ∃ j, GreenL a (rep j)) (hj₀ : rep j₀ = e₀.val)
  (r r' : J → FreeMonoid X)
  (hr : IsSchreierSystem e₀ j₀ rep hsurj r) (hr' : IsSchreierInv e₀ rep r r')

include j₀ hrep hinj hj₀ hr hr'

local notation "act" => ruskucAct e₀.val rep hsurj
local notation "rwf" => ruskucRewrite e₀ rep hrep hinj hsurj
local notation "rels" => ruskucRels e₀ rep hrep hinj hsurj r
local notation "rw_mul" => ruskucRewrite_mul e₀ rep hrep hinj hsurj
local notation "bwd" => ruskucBackward e₀ rep hrep hinj hsurj r j₀ hj₀
local notation "mk_sch" => mk_ruskucRewrite_schreier_eq_one e₀ rep hrep hinj hsurj r j₀ hr
local notation "mk_bwd" => mk_ruskucRewrite_eq_backward e₀ rep hrep hinj hsurj r j₀ hj₀

private lemma ruskucWordVal_mem_greenHClass {j k : J} {w : FreeMonoid X}
    (hw : act j (evalWord R w) = some k) :
    mulWithOneRight e₀.val (evalWord R (r j) * evalWord R w * evalWord R (r' k)) ∈
      greenHClass e₀.val := by
  let c := mulWithOneRight e₀.val (evalWord R (r j) * evalWord R w)
  obtain ⟨hcR, hcL⟩ := (ruskucAct_eq_some_iff hinj).mp (by
    rw [ruskucAct_mul_eq_some hrep hinj (hr.2.2 j), hw] :
    act j₀ (evalWord R (r j) * evalWord R w) = some k)
  rw [show mulWithOneRight (rep j₀) (evalWord R (r j) * evalWord R w) = c from by rw [hj₀]]
    at hcR hcL
  let xk := mulWithOneRight e₀.val (evalWord R (r k))
  obtain ⟨_, hxkL⟩ := (ruskucAct_eq_some_iff hinj).mp (hr.2.2 k)
  rw [show mulWithOneRight (rep j₀) (evalWord R (r k)) = xk from by rw [hj₀]] at hxkL
  have hxk_inv : (xk : WithOne (PresentedSemigroup R)) * evalWord R (r' k) = ↑e₀.val := by
    rw [coe_mulWithOneRight]; exact hr'.1 k e₀.val (mem_greenHClass_self e₀.val)
  have hz_eq : ((mulWithOneRight e₀.val (evalWord R (r j) * evalWord R w * evalWord R (r' k)) :
      PresentedSemigroup R) : WithOne (PresentedSemigroup R)) = ↑c * evalWord R (r' k) := by
    simp only [coe_mulWithOneRight, c, mul_assoc]
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hcL.trans hxkL.symm
  obtain ⟨_, ⟨v', hv'⟩⟩ := mem_greenRClass_iff.mp hcR
  exact ⟨⟨⟨p, by rw [hz_eq, ← hxk_inv, ← mul_assoc, hp]⟩,
      ⟨q, by rw [hz_eq, ← mul_assoc, hq, hxk_inv]⟩⟩,
    ⟨⟨_, (coe_mulWithOneRight e₀.val _).symm⟩,
      ⟨evalWord R (r k) * v', by rw [← mul_assoc, hz_eq, hr'.2 k c ⟨hcR, hcL⟩, hv']⟩⟩⟩

local notation "Hmem" => ruskucWordVal_mem_greenHClass e₀ j₀ rep hrep hinj hsurj hj₀ r r' hr hr'

private noncomputable def ruskucGenMap : RuskucGen e₀ rep hsurj → MaximalSubgroup e₀ := fun p ↦
  ⟨mulWithOneRight e₀.val (evalWord R (r p.1.1) * ↑(of R p.1.2) *
      evalWord R (r' ((act p.1.1 ↑(of R p.1.2)).get (Option.isSome_iff_ne_none.mpr p.2)))),
    by simpa only [evalWord_of] using (Hmem
      (by simpa only [evalWord_of] using
        (Option.some_get (Option.isSome_iff_ne_none.mpr p.2)).symm :
        act p.1.1 (evalWord R (FreeMonoid.of p.1.2)) = _))⟩

local notation "gmap" => ruskucGenMap e₀ j₀ rep hrep hinj hsurj hj₀ r r' hr hr'

private lemma ruskucWordSub_one (j : J) :
    (⟨mulWithOneRight e₀.val (evalWord R (r j) * evalWord R 1 * evalWord R (r' j)),
      Hmem (by rw [map_one, ruskucAct_one e₀.val rep hrep hinj hsurj] :
        act j (evalWord R 1) = some j)⟩ : MaximalSubgroup e₀) = 1 :=
  MaximalSubgroup.ext <| WithOne.coe_inj.mp <| by
    simpa only [MaximalSubgroup.val_one, coe_mulWithOneRight, map_one, mul_one, ← mul_assoc] using
      hr'.1 j e₀.val (mem_greenHClass_self e₀.val)

private lemma ruskucWordSub_mul {j k m : J} {u v : FreeMonoid X}
    (hu : act j (evalWord R u) = some k) (hv : act k (evalWord R v) = some m)
    (huv : act j (evalWord R (u * v)) = some m) :
    (⟨mulWithOneRight e₀.val (evalWord R (r j) * evalWord R (u * v) * evalWord R (r' m)),
      Hmem huv⟩ : MaximalSubgroup e₀) =
      ⟨mulWithOneRight e₀.val (evalWord R (r j) * evalWord R u * evalWord R (r' k)), Hmem hu⟩ *
      ⟨mulWithOneRight e₀.val (evalWord R (r k) * evalWord R v * evalWord R (r' m)),
        Hmem hv⟩ := by
  apply MaximalSubgroup.ext; apply WithOne.coe_inj.mp
  let a : MaximalSubgroup e₀ :=
    ⟨mulWithOneRight e₀.val (evalWord R (r j) * evalWord R u * evalWord R (r' k)), Hmem hu⟩
  have hae : (a.val : WithOne (PresentedSemigroup R)) * ↑e₀.val = ↑a.val := by
    rw [← WithOne.coe_mul, e₀.isIdempotent.mul_eq_left_of_greenLLE a.mem.greenL.1]
  let c := mulWithOneRight e₀.val (evalWord R (r j) * evalWord R u)
  obtain ⟨hcR, hcL⟩ := (ruskucAct_eq_some_iff hinj).mp (by
    rw [ruskucAct_mul_eq_some hrep hinj (hr.2.2 j), hu] :
    act j₀ (evalWord R (r j) * evalWord R u) = some k)
  rw [show mulWithOneRight (rep j₀) (evalWord R (r j) * evalWord R u) = c from by rw [hj₀]]
    at hcR hcL
  rw [MaximalSubgroup.val_mul, WithOne.coe_mul]
  calc ((mulWithOneRight e₀.val (evalWord R (r j) * evalWord R (u * v) * evalWord R (r' m)) :
        PresentedSemigroup R) : WithOne (PresentedSemigroup R))
      = (↑c * evalWord R (r' k)) * evalWord R (r k) * evalWord R v * evalWord R (r' m) := by
          rw [hr'.2 k c ⟨hcR, hcL⟩]; simp only [coe_mulWithOneRight, map_mul, c, mul_assoc]
    _ = ↑a.val * ↑e₀.val * (evalWord R (r k) * evalWord R v * evalWord R (r' m)) := by
          rw [hae, show (a.val : WithOne (PresentedSemigroup R)) = ↑c * evalWord R (r' k) from by
            simp only [a, coe_mulWithOneRight, c, mul_assoc]]; simp only [mul_assoc]
    _ = ↑a.val * ((mulWithOneRight e₀.val (evalWord R (r k) * evalWord R v * evalWord R (r' m)) :
          PresentedSemigroup R) : WithOne (PresentedSemigroup R)) := by
          simp only [coe_mulWithOneRight, mul_assoc]

private lemma lift_ruskucGenMap_rewrite (j : J) (w : FreeMonoid X)
    (hw_ne : act j (evalWord R w) ≠ none) {k : J} (hk : act j (evalWord R w) = some k) :
    FreeGroup.lift gmap (rwf j w hw_ne) =
      ⟨mulWithOneRight e₀.val (evalWord R (r j) * evalWord R w * evalWord R (r' k)), Hmem hk⟩ := by
  induction w using FreeMonoid.inductionOn' generalizing j with
  | one =>
    have hkj := Option.some.inj ((ruskucAct_one e₀.val rep hrep hinj hsurj j).symm.trans hk)
    subst hkj; rw [ruskucRewrite_one, map_one]
    exact (ruskucWordSub_one e₀ j₀ rep hrep hinj hsurj hj₀ r r' hr hr' j).symm
  | of_mul x w' ih =>
    have hx := ruskucAct_mul_ne_none_left hrep hinj
      (by simpa only [map_mul, evalWord_of] using hw_ne)
    let j₁ := (act j ↑(of R x)).get (Option.isSome_iff_ne_none.mpr hx)
    have hj₁ : act j ↑(of R x) = some j₁ := (Option.some_get _).symm
    have hw' : act j₁ (evalWord R w') ≠ none := by
      rw [← ruskucAct_mul_eq_some hrep hinj hj₁]; simpa only [map_mul, evalWord_of] using hw_ne
    have hkw' : act j₁ (evalWord R w') = some k := by
      rwa [← ruskucAct_mul_eq_some hrep hinj hj₁, ← evalWord_of, ← map_mul]
    rw [ruskucRewrite_of_mul e₀ rep hrep hinj hsurj j x w' hw_ne hx hj₁ hw', map_mul,
      FreeGroup.lift_apply_of, ih j₁ hw' hkw']
    exact (ruskucWordSub_mul e₀ j₀ rep hrep hinj hsurj hj₀ r r' hr hr' hj₁ hkw' hk).symm

local notation "lift_rw" => lift_ruskucGenMap_rewrite e₀ j₀ rep hrep hinj hsurj hj₀ r r' hr hr'

private lemma ruskucForwardRel_proof {g : FreeGroup (RuskucGen e₀ rep hsurj)} (hg : g ∈ rels) :
    FreeGroup.lift gmap g = 1 := by
  rcases hg with ⟨j, x, hx, k, hact, hrx, rfl⟩ | ⟨j, u, v, huv, hu, hv, rfl⟩
  · rw [FreeGroup.lift_apply_of]; refine MaximalSubgroup.ext <| WithOne.coe_inj.mp ?_
    dsimp only [ruskucGenMap, MaximalSubgroup.val_one]
    rw [Option.some.inj ((Option.some_get (Option.isSome_iff_ne_none.mpr hx)).trans hact),
      coe_mulWithOneRight, ← evalWord_of, ← map_mul, hrx, ← mul_assoc]
    exact hr'.1 k e₀.val (mem_greenHClass_self e₀.val)
  · have hev : evalWord R (toFreeMonoid u) = evalWord R (toFreeMonoid v) := by
      simp only [evalWord_toFreeMonoid, mk_eq_mk_of_mem huv]
    let k := (act j (evalWord R (toFreeMonoid u))).get (Option.isSome_iff_ne_none.mpr hu)
    have hk_u : act j (evalWord R (toFreeMonoid u)) = some k := (Option.some_get _).symm
    rw [map_mul, map_inv, mul_inv_eq_one, lift_rw j _ hu hk_u, lift_rw j _ hv (hev ▸ hk_u)]
    apply MaximalSubgroup.ext; simp only [hev]

private noncomputable def ruskucForward : PresentedGroup rels →* MaximalSubgroup e₀ :=
  PresentedGroup.toGroup fun _ hg ↦
    ruskucForwardRel_proof e₀ j₀ rep hrep hinj hsurj hj₀ r r' hr hr' hg

local notation "fwd" => ruskucForward e₀ j₀ rep hrep hinj hsurj hj₀ r r' hr hr'

private lemma ruskucAct_schreierInv (k : J) : act k (evalWord R (r' k)) = some j₀ := by
  let xk := mulWithOneRight e₀.val (evalWord R (r k))
  obtain ⟨_, hxkL⟩ := (ruskucAct_eq_some_iff hinj).mp (hr.2.2 k)
  rw [show mulWithOneRight (rep j₀) (evalWord R (r k)) = xk from by rw [hj₀]] at hxkL
  have hxk_inv : (xk : WithOne (PresentedSemigroup R)) * evalWord R (r' k) = ↑e₀.val := by
    rw [coe_mulWithOneRight]; exact hr'.1 k e₀.val (mem_greenHClass_self e₀.val)
  have hy_eq := coe_mulWithOneRight (rep k) (evalWord R (r' k))
  have hyR : GreenR (mulWithOneRight (rep k) (evalWord R (r' k))) e₀.val := GreenR.trans
    ⟨⟨evalWord R (r' k), hy_eq.symm⟩, ⟨evalWord R (r k), by
      rw [hy_eq]; exact hr'.2 k (rep k) ⟨mem_greenRClass_iff.mpr (hrep k), GreenL.refl _⟩⟩⟩
    (hrep k)
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := hxkL.symm
  exact (ruskucAct_eq_some_iff hinj).mpr ⟨mem_greenRClass_iff.mpr hyR, by
    rw [hj₀]; exact ⟨⟨p, by rw [hy_eq, ← hxk_inv, ← mul_assoc, hp]⟩,
      ⟨q, by rw [hy_eq, ← mul_assoc, hq, hxk_inv]⟩⟩⟩

private lemma mk_ruskucRewrite_schreierInv_eq_one (k : J)
    (h : act k (evalWord R (r' k)) ≠ none) :
    PresentedGroup.mk rels (rwf k (r' k) h) = 1 := by
  have hrk_act := hr.2.2 k
  have hrkr'k_ne : act j₀ (evalWord R (r k * r' k)) ≠ none := by
    rw [map_mul, ruskucAct_mul_eq_some hrep hinj hrk_act]; exact h
  have heq := mk_bwd 1 (r k * r' k)
    (by rw [map_mul, ← mul_assoc]; exact hr'.1 k e₀.val (mem_greenHClass_self e₀.val)) hrkr'k_ne
  rwa [rw_mul j₀ (r k) (r' k) hrkr'k_ne (hrk_act ▸ Option.some_ne_none k) hrk_act h,
    map_mul, mk_sch k _, one_mul, map_one] at heq

private lemma ruskucEquiv_left_inv : (bwd).comp fwd = MonoidHom.id _ := by
  ext p; rcases p with ⟨⟨j, x⟩, hx⟩
  change bwd (fwd (PresentedGroup.of ⟨(j, x), hx⟩)) = PresentedGroup.of ⟨(j, x), hx⟩
  rw [show fwd (PresentedGroup.of ⟨(j, x), hx⟩) = gmap ⟨(j, x), hx⟩ from
    PresentedGroup.toGroup.of _]
  let k := (act j ↑(of R x)).get (Option.isSome_iff_ne_none.mpr hx)
  have hk : act j (evalWord R (FreeMonoid.of x)) = some k := (Option.some_get _).symm
  have hr'k_ne := ruskucAct_schreierInv e₀ j₀ rep hrep hinj hsurj hj₀ r r' hr hr' k ▸
    Option.some_ne_none j₀
  have hxr'k_ne : act j (evalWord R (FreeMonoid.of x * r' k)) ≠ none := by
    rw [map_mul, ruskucAct_mul_eq_some hrep hinj hk]; exact hr'k_ne
  have hm_ne : act j₀ (evalWord R (r j * (FreeMonoid.of x * r' k))) ≠ none := by
    rw [map_mul, ruskucAct_mul_eq_some hrep hinj (hr.2.2 j)]; exact hxr'k_ne
  have hm_eq : (e₀.val : WithOne (PresentedSemigroup R)) *
      evalWord R (r j * (FreeMonoid.of x * r' k)) = ↑(gmap ⟨(j, x), hx⟩).val := by
    dsimp only [ruskucGenMap, k]
    simp only [map_mul, evalWord_of, coe_mulWithOneRight, mul_assoc]
  have heq := (mk_bwd _ _ hm_eq hm_ne).symm
  rwa [rw_mul j₀ _ _ hm_ne (hr.2.2 j ▸ Option.some_ne_none j) (hr.2.2 j) hxr'k_ne,
    ruskucRewrite_of_mul e₀ rep hrep hinj hsurj j x (r' k) hxr'k_ne hx hk hr'k_ne, map_mul,
    map_mul, mk_sch j _,
    mk_ruskucRewrite_schreierInv_eq_one e₀ j₀ rep hrep hinj hsurj hj₀ r r' hr hr' k hr'k_ne,
    one_mul, mul_one] at heq

private lemma ruskucEquiv_right_inv : (fwd).comp bwd = MonoidHom.id _ := by
  ext a
  have hw_act := ruskucAct_choose_mk_eq_some e₀ rep hinj hsurj j₀ hj₀ a
  have hw_ne := hw_act ▸ Option.some_ne_none j₀
  change (FreeGroup.lift gmap (rwf j₀ (toFreeMonoid (Classical.choose (surjective_mk R a.val)))
    hw_ne)).val = a.val
  rw [lift_rw j₀ _ hw_ne hw_act]; apply WithOne.coe_inj.mp
  have hae : (e₀.val : WithOne (PresentedSemigroup R)) * ↑a.val = ↑a.val := by
    rw [← WithOne.coe_mul, e₀.isIdempotent.mul_eq_right_of_greenRLE a.mem.greenR.1]
  simpa only [coe_mulWithOneRight, hr.1, map_one, evalWord_toFreeMonoid,
    Classical.choose_spec (surjective_mk R a.val), one_mul, mul_one, ← mul_assoc, hae] using
    hr'.1 j₀ a.val a.mem

end ForwardAndEquiv

end PresentationTheorem

end PresentedSemigroup

end

public section

namespace PresentedSemigroup

open Semigroup

/-- **Ruškuc's Reidemeister–Schreier Presentation Theorem**: the maximal subgroup $H_{e_0}$ of
`PresentedSemigroup R` is isomorphic to `PresentedGroup (ruskucRels ...)`. -/
noncomputable def maximalSubgroupMulEquivRuskuc
    {X : Type*} {R : Set (FreeSemigroup X × FreeSemigroup X)}
    (e₀ : IdempotentPoset (PresentedSemigroup R)) {J : Type*}
    (j₀ : J) (rep : J → PresentedSemigroup R)
    (hrep : ∀ j, GreenR (rep j) e₀.val) (hinj : ∀ j k, GreenL (rep j) (rep k) → j = k)
    (hsurj : ∀ a, GreenR a e₀.val → ∃ j, GreenL a (rep j)) (hj₀ : rep j₀ = e₀.val)
    (r r' : J → FreeMonoid X)
    (hr : IsSchreierSystem e₀ j₀ rep hsurj r) (hr' : IsSchreierInv e₀ rep r r') :
    IdempotentPoset.MaximalSubgroup e₀ ≃*
      PresentedGroup (ruskucRels e₀ rep hrep hinj hsurj r) :=
  MulEquiv.symm <|
    (ruskucForward e₀ j₀ rep hrep hinj hsurj hj₀ r r' hr hr').toMulEquiv
      (ruskucBackward e₀ rep hrep hinj hsurj r j₀ hj₀)
      (ruskucEquiv_left_inv e₀ j₀ rep hrep hinj hsurj hj₀ r r' hr hr')
      (ruskucEquiv_right_inv e₀ j₀ rep hrep hinj hsurj hj₀ r r' hr hr')

@[simp, grind =]
theorem maximalSubgroupMulEquivRuskuc_symm_apply_of
    {X : Type*} {R : Set (FreeSemigroup X × FreeSemigroup X)}
    (e₀ : IdempotentPoset (PresentedSemigroup R)) {J : Type*}
    (j₀ : J) (rep : J → PresentedSemigroup R)
    (hrep : ∀ j, GreenR (rep j) e₀.val) (hinj : ∀ j k, GreenL (rep j) (rep k) → j = k)
    (hsurj : ∀ a, GreenR a e₀.val → ∃ j, GreenL a (rep j)) (hj₀ : rep j₀ = e₀.val)
    (r r' : J → FreeMonoid X)
    (hr : IsSchreierSystem e₀ j₀ rep hsurj r) (hr' : IsSchreierInv e₀ rep r r')
    (p : RuskucGen e₀ rep hsurj) :
    ((maximalSubgroupMulEquivRuskuc e₀ j₀ rep hrep hinj hsurj hj₀ r r' hr hr').symm
        (PresentedGroup.of p)).val =
      mulWithOneRight e₀.val
        (evalWord R (r p.1.1) * ↑(of R p.1.2) *
          evalWord R (r' ((ruskucAct e₀.val rep hsurj p.1.1 ↑(of R p.1.2)).get
            (Option.isSome_iff_ne_none.mpr p.2)))) :=
  congrArg IdempotentPoset.MaximalSubgroup.val <|
    PresentedGroup.toGroup.of
      (fun _ hg ↦ ruskucForwardRel_proof e₀ j₀ rep hrep hinj hsurj hj₀ r r' hr hr' hg)

/-- Evaluation of `maximalSubgroupMulEquivRuskuc` on an element `a` represented by `w`. -/
theorem maximalSubgroupMulEquivRuskuc_apply_mk
    {X : Type*} {R : Set (FreeSemigroup X × FreeSemigroup X)}
    (e₀ : IdempotentPoset (PresentedSemigroup R)) {J : Type*}
    (j₀ : J) (rep : J → PresentedSemigroup R)
    (hrep : ∀ j, GreenR (rep j) e₀.val) (hinj : ∀ j k, GreenL (rep j) (rep k) → j = k)
    (hsurj : ∀ a, GreenR a e₀.val → ∃ j, GreenL a (rep j)) (hj₀ : rep j₀ = e₀.val)
    (r r' : J → FreeMonoid X)
    (hr : IsSchreierSystem e₀ j₀ rep hsurj r) (hr' : IsSchreierInv e₀ rep r r')
    {a : IdempotentPoset.MaximalSubgroup e₀} {w : FreeSemigroup X} (hw_mk : mk R w = a.val)
    (hw : ruskucAct e₀.val rep hsurj j₀ (evalWord R (FreeSemigroup.toFreeMonoid w)) ≠ none) :
    maximalSubgroupMulEquivRuskuc e₀ j₀ rep hrep hinj hsurj hj₀ r r' hr hr' a =
      PresentedGroup.mk (ruskucRels e₀ rep hrep hinj hsurj r)
        (ruskucRewrite e₀ rep hrep hinj hsurj j₀ (FreeSemigroup.toFreeMonoid w) hw) :=
  mk_ruskucRewrite_eq_of_con e₀ rep hrep hinj hsurj r
    (mk_eq_mk_iff.mp ((Classical.choose_spec (surjective_mk R a.val)).trans hw_mk.symm)) j₀ _ hw

/-! ### 5. Nontrivial Positive and Negative Witnesses -/

section NontrivialWitnesses

private def c2Rels : Set (FreeSemigroup Bool × FreeSemigroup Bool) :=
  { (FreeSemigroup.of false * FreeSemigroup.of false * FreeSemigroup.of false,
      FreeSemigroup.of false),
    (FreeSemigroup.of true, FreeSemigroup.of false * FreeSemigroup.of false) }

private def c2ToZMod2 : PresentedSemigroup c2Rels →ₙ* Multiplicative (ZMod 2) :=
  PresentedSemigroup.lift (fun b ↦ if b then 1 else Multiplicative.ofAdd 1)
    fun _ _ huv ↦ by rcases huv with h | h <;> cases h <;> decide

private lemma c2_true_eq : of c2Rels true = of c2Rels false * of c2Rels false :=
  mk_eq_mk_of_mem (Or.inr rfl)

private lemma c2_fff_eq : of c2Rels false * of c2Rels false * of c2Rels false = of c2Rels false :=
  mk_eq_mk_of_mem (Or.inl rfl)

private lemma c2_idem_true : IsIdempotentElem (of c2Rels true) := by
  rw [IsIdempotentElem, c2_true_eq]; simp only [← mul_assoc]; rw [c2_fff_eq, ← c2_true_eq]

private lemma c2_mul_ft : of c2Rels false * of c2Rels true = of c2Rels false := by
  rw [c2_true_eq, ← mul_assoc, c2_fff_eq]

private lemma c2_mul_tf : of c2Rels true * of c2Rels false = of c2Rels false := by
  rw [c2_true_eq, c2_fff_eq]

private lemma c2_mem_greenH_false : of c2Rels false ∈ greenHClass (of c2Rels true) :=
  ⟨⟨⟨↑(of c2Rels false), by rw [← WithOne.coe_mul, c2_mul_ft]⟩,
      ⟨↑(of c2Rels false), by rw [← WithOne.coe_mul, ← c2_true_eq]⟩⟩,
    ⟨⟨↑(of c2Rels false), by rw [← WithOne.coe_mul, c2_mul_tf]⟩,
      ⟨↑(of c2Rels false), by rw [← WithOne.coe_mul, ← c2_true_eq]⟩⟩⟩

private lemma c2_hsurj :
    ∀ a, GreenR a (of c2Rels true) → ∃ _ : Unit, GreenL a (of c2Rels true) := by
  intro a ha; clear ha; induction a using PresentedSemigroup.inductionOn with | h w =>
  have hcases : mk c2Rels w = of c2Rels false ∨ mk c2Rels w = of c2Rels true := by
    induction w using FreeSemigroup.recOnMul with
    | ih1 b => cases b <;> [exact Or.inl rfl; exact Or.inr rfl]
    | ih2 b _ _ hw' => cases b <;> rcases hw' with h | h <;> rw [map_mul, mk_of, h] <;>
      first | exact Or.inl c2_mul_ft | exact Or.inl c2_mul_tf |
        exact Or.inr c2_true_eq.symm | exact Or.inr c2_idem_true.eq
  exact hcases.elim (fun h ↦ ⟨(), h ▸ c2_mem_greenH_false.greenL⟩)
    (fun h ↦ ⟨(), h ▸ GreenL.refl _⟩)

/-- Positive `[Nontrivial]` witness: a two-element group presentation on `Bool`
has a nontrivial maximal subgroup isomorphic to `PresentedGroup (ruskucRels ...)`, with valid
`IsSchreierSystem` and `IsSchreierInv`. -/
theorem exists_nontrivial_maximalSubgroup_ruskuc :
    ∃ (R : Set (FreeSemigroup Bool × FreeSemigroup Bool))
      (e₀ : IdempotentPoset (PresentedSemigroup R))
      (hrep : ∀ _ : Unit, GreenR e₀.val e₀.val)
      (hinj : ∀ j k : Unit, GreenL e₀.val e₀.val → j = k)
      (hsurj : ∀ a, GreenR a e₀.val → ∃ _ : Unit, GreenL a e₀.val),
      Nontrivial (IdempotentPoset.MaximalSubgroup e₀) ∧
      IsSchreierSystem e₀ () (fun _ : Unit ↦ e₀.val) hsurj (fun _ : Unit ↦ 1) ∧
      IsSchreierInv e₀ (fun _ : Unit ↦ e₀.val) (fun _ : Unit ↦ 1) (fun _ : Unit ↦ 1) ∧
      Nontrivial (PresentedGroup
        (ruskucRels e₀ (fun _ : Unit ↦ e₀.val) hrep hinj hsurj (fun _ : Unit ↦ 1))) := by
  let e₀ : IdempotentPoset (PresentedSemigroup c2Rels) := ⟨of c2Rels true, c2_idem_true⟩
  have hr : IsSchreierSystem e₀ () (fun _ : Unit ↦ e₀.val) c2_hsurj (fun _ : Unit ↦ 1) :=
    ⟨rfl, fun _ u v huv ↦ ⟨(), FreeMonoid.ext (List.append_eq_nil_iff.mp
        (by simpa only [FreeMonoid.toList_one, FreeMonoid.toList_mul] using
          congrArg FreeMonoid.toList huv.symm)).1.symm⟩,
      fun _ ↦ by simp only [map_one, ruskucAct_one e₀.val _ (fun _ ↦ GreenR.refl _)
        (fun _ _ _ ↦ rfl) c2_hsurj]⟩
  have hr' : IsSchreierInv e₀ (fun _ : Unit ↦ e₀.val) (fun _ : Unit ↦ 1) (fun _ : Unit ↦ 1) :=
    ⟨fun _ _ _ ↦ by simp only [map_one, mul_one], fun _ _ _ ↦ by simp only [map_one, mul_one]⟩
  have hnt : Nontrivial (IdempotentPoset.MaximalSubgroup e₀) := ⟨⟨⟨of c2Rels false,
    c2_mem_greenH_false⟩, 1, fun h ↦ absurd (congrArg c2ToZMod2
      (congrArg IdempotentPoset.MaximalSubgroup.val h)) (by
      simp only [c2ToZMod2, PresentedSemigroup.lift_of]; decide)⟩⟩
  exact ⟨c2Rels, e₀, fun _ ↦ GreenR.refl _, fun _ _ _ ↦ rfl, c2_hsurj, hnt, hr, hr',
    (Equiv.nontrivial_congr (maximalSubgroupMulEquivRuskuc e₀ () (fun _ ↦ e₀.val)
      (fun _ ↦ GreenR.refl _) (fun _ _ _ ↦ rfl) c2_hsurj rfl (fun _ ↦ 1) (fun _ ↦ 1)
      hr hr').toEquiv).mp hnt⟩

/-- Negative `[Nontrivial]` witnesses for `IsSchreierSystem` and `IsSchreierInv` on a
nontrivial presented semigroup over `Bool`. -/
theorem not_isSchreierSystem_and_not_isSchreierInv_witness :
    ∃ (R : Set (FreeSemigroup Bool × FreeSemigroup Bool))
      (e₀ : IdempotentPoset (PresentedSemigroup R))
      (hsurj : ∀ a, GreenR a e₀.val → ∃ _ : Unit, GreenL a e₀.val),
      ¬ IsSchreierSystem e₀ () (fun _ : Unit ↦ e₀.val) hsurj
          (fun _ : Unit ↦ FreeMonoid.of false) ∧
      ¬ IsSchreierInv e₀ (fun _ : Unit ↦ e₀.val) (fun _ : Unit ↦ 1)
          (fun _ : Unit ↦ FreeMonoid.of false) := by
  refine ⟨c2Rels, ⟨of c2Rels true, c2_idem_true⟩, c2_hsurj,
    fun hS ↦ FreeMonoid.of_ne_one false hS.1, fun hI ↦ ?_⟩
  have hmul := hI.1 () (of c2Rels true) (mem_greenHClass_self _)
  simp only [map_one, mul_one, evalWord_of] at hmul
  have hmap := congrArg c2ToZMod2 (WithOne.coe_inj.mp (by rw [WithOne.coe_mul]; exact hmul) :
    of c2Rels true * of c2Rels false = of c2Rels true)
  simp only [map_mul, c2ToZMod2, PresentedSemigroup.lift_of] at hmap
  exact absurd hmap (by decide)

end NontrivialWitnesses

end PresentedSemigroup

end
