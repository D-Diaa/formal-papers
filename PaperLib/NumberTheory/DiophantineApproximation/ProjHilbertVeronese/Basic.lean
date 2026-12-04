module

public import PaperLib.NumberTheory.Height.ProjectiveMorphism
public import TauCeti.LinearAlgebra.Projectivization.BaseChange

import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Projective Ideal Zero Loci and Absolute Multiplicative Projective Height

Under standard Lean axioms, projective ideal zero loci `Projectivization.idealZeroLocus` and
absolute multiplicative
projective Weil height `Projectivization.absMulHeight` on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers (`Projectivization.zeroLocus`, `Projectivization.veronese`,
`TauCeti.absoluteProjectiveTupleHeight`), together with field-isomorphism transport and Northcott
finiteness.

## Main declarations

- **Ideal zero loci (`Projectivization`)**:
  `idealZeroLocus`, `idealZeroLocus_def`, `mem_idealZeroLocus_iff`, `mem_idealZeroLocus_mk_iff`,
  `mem_idealZeroLocus_iff_eval_rep`, `idealZeroLocus_anti`, `idealZeroLocus_bot`,
  `idealZeroLocus_top`, `mapProjective_mem_idealZeroLocus_iff`,
  `MvPolynomial.nontrivial_idealZeroLocus_bot_fin_two_rat`.
- **Absolute projective height (`Projectivization`)**:
  `absMulHeight`, `absMulHeight_def`, `absMulHeight_mk`,
  `absMulHeight_eq_absoluteProjectiveTupleHeight`, `one_le_absMulHeight`, `absMulHeight_pos`,
  `absMulHeight_veronese`, `absMulHeight_mapProjective`, `absMulHeight_mapProjective_ringEquiv`,
  `instNorthcottAbsMulHeight`, `finite_absMulHeight_le`.
-/

public section

open MvPolynomial
open scoped LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

namespace Projectivization

section IdealZeroLocus

variable {K : Type*} [Field K] {κ : Type*}

/-- The projective zero locus $V(I)(K) \subseteq \mathbb{P}_K(K^\kappa)$ of an ideal
$I \subseteq K[X_i : i \in \kappa]$, defined directly as the `Projectivization.zeroLocus` of the
polynomials in `I`. -/
def idealZeroLocus (I : Ideal (MvPolynomial κ K)) : Set (ℙ K (κ → K)) :=
  zeroLocus (fun f : I ↦ (f : MvPolynomial κ K))

/-- Unfolding equation for `Projectivization.idealZeroLocus`. -/
theorem idealZeroLocus_def (I : Ideal (MvPolynomial κ K)) :
    idealZeroLocus I = zeroLocus (fun f : I ↦ (f : MvPolynomial κ K)) := by rfl

/-- Membership in `Projectivization.idealZeroLocus I`: every polynomial in `I` vanishes on every
vector in the line `p.submodule`. -/
@[simp, grind =]
theorem mem_idealZeroLocus_iff {I : Ideal (MvPolynomial κ K)} {p : ℙ K (κ → K)} :
    p ∈ idealZeroLocus I ↔ ∀ F ∈ I, ∀ v ∈ p.submodule, MvPolynomial.eval v F = 0 := by
  simp [idealZeroLocus, mem_zeroLocus_iff]

/-- Representative-independence of `idealZeroLocus` for homogeneous ideals:
`[x] ∈ idealZeroLocus I` if and only if every polynomial in `I` vanishes at `x`. -/
theorem mem_idealZeroLocus_mk_iff {I : Ideal (MvPolynomial κ K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule κ K)) {x : κ → K} (hx : x ≠ 0) :
    mk K x hx ∈ idealZeroLocus I ↔ ∀ F ∈ I, MvPolynomial.eval x F = 0 := by
  classical
  rw [idealZeroLocus_def, mk_mem_zeroLocus_iff_forall_smul]
  refine ⟨fun h F hF ↦ by simpa using h ⟨F, hF⟩ 1, fun hxI ⟨F, hF⟩ c ↦ ?_⟩
  change MvPolynomial.eval (c • x) F = 0
  rw [← DirectSum.sum_support_decompose (homogeneousSubmodule κ K) F, map_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hmH := (mem_homogeneousSubmodule m _).mp
    (Subtype.prop (DirectSum.decompose (homogeneousSubmodule κ K) F m))
  rw [hmH.eval_smul, hxI _ (hI m hF), mul_zero]

/-- For a homogeneous ideal `I`, membership `p ∈ idealZeroLocus I` is equivalent to vanishing of
every `F ∈ I` on the chosen representative `p.rep`. -/
theorem mem_idealZeroLocus_iff_eval_rep {I : Ideal (MvPolynomial κ K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule κ K)) (p : ℙ K (κ → K)) :
    p ∈ idealZeroLocus I ↔ ∀ F ∈ I, MvPolynomial.eval p.rep F = 0 := by
  conv_lhs => rw [← p.mk_rep]
  exact mem_idealZeroLocus_mk_iff hI p.rep_ne_zero

/-- Inclusion of ideals reverses `idealZeroLocus`. -/
theorem idealZeroLocus_anti {I J : Ideal (MvPolynomial κ K)} (hIJ : I ≤ J) :
    idealZeroLocus J ⊆ idealZeroLocus I := by
  intro p hp; rw [mem_idealZeroLocus_iff] at hp ⊢; exact fun F hF ↦ hp F (hIJ hF)

/-- The projective zero locus of the zero ideal `⊥` is all of projective space. -/
@[simp]
theorem idealZeroLocus_bot :
    idealZeroLocus (⊥ : Ideal (MvPolynomial κ K)) = Set.univ := by ext p; simp

/-- The projective zero locus of the unit ideal `⊤` is empty. -/
@[simp]
theorem idealZeroLocus_top :
    idealZeroLocus (⊤ : Ideal (MvPolynomial κ K)) = ∅ := by
  ext p
  simp only [mem_idealZeroLocus_iff, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨1, Submodule.mem_top, 0, Submodule.zero_mem _, by simp⟩

/-- Transport of `idealZeroLocus` along any field isomorphism `e : K ≃+* L` via
`RingHom.mapProjective` and `MvPolynomial.mapEquiv`. -/
theorem mapProjective_mem_idealZeroLocus_iff {L : Type*} [Field L] (e : K ≃+* L)
    (I : Ideal (MvPolynomial κ K)) (p : ℙ K (κ → K)) :
    e.toRingHom.mapProjective p ∈
        idealZeroLocus (I.map (MvPolynomial.mapEquiv κ e).toRingHom) ↔
      p ∈ idealZeroLocus I := by
  induction p using Projectivization.ind with | h x hx => ?_
  rw [RingHom.mapProjective_mk, idealZeroLocus_def, idealZeroLocus_def,
    mk_mem_zeroLocus_iff_forall_smul, mk_mem_zeroLocus_iff_forall_smul]
  have heval (c : K) (F : MvPolynomial κ K) :
      MvPolynomial.eval ((e c) • (e.toRingHom ∘ x)) ((MvPolynomial.mapEquiv κ e).toRingHom F) =
        e (MvPolynomial.eval (c • x) F) := by
    rw [show (e c) • (e.toRingHom ∘ x) = e.toRingHom ∘ (c • x) from
      funext fun i ↦ (map_mul e c (x i)).symm]
    change MvPolynomial.eval (e.toRingHom ∘ (c • x)) (MvPolynomial.map e.toRingHom F) =
      e.toRingHom (MvPolynomial.eval (c • x) F)
    induction F using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, map_mul, map_mul, hp]; simp
  refine ⟨fun h ⟨F, hF⟩ c ↦ ?_, fun h ⟨G, hG⟩ c' ↦ ?_⟩
  · have h0 := h ⟨(MvPolynomial.mapEquiv κ e).toRingHom F,
      Ideal.mem_map_of_mem (MvPolynomial.mapEquiv κ e).toRingHom hF⟩ (e c)
    exact (map_eq_zero e).mp (heval c F ▸ h0)
  · rw [Ideal.mem_map_iff_of_surjective (MvPolynomial.mapEquiv κ e).toRingHom
      (MvPolynomial.mapEquiv κ e).surjective] at hG
    rcases hG with ⟨F, hF, rfl⟩
    rw [← e.apply_symm_apply c', heval, h ⟨F, hF⟩ (e.symm c'), map_zero]

end IdealZeroLocus

section AbsMulHeight

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]

/-- The absolute multiplicative Weil height $H(p) = H_K(p)^{1 / [K : \mathbb{Q}]}$ of a projective
point $p \in \mathbb{P}_K(K^\iota)$ over a number field $K$. -/
noncomputable def absMulHeight (p : ℙ K (ι → K)) : ℝ :=
  p.mulHeight ^ (Module.finrank ℚ K : ℝ)⁻¹

/-- Unfolding equation for `Projectivization.absMulHeight`. -/
theorem absMulHeight_def (p : ℙ K (ι → K)) :
    p.absMulHeight = p.mulHeight ^ (Module.finrank ℚ K : ℝ)⁻¹ := by rfl

/-- The absolute multiplicative projective height of `mk K x hx` equals
`TauCeti.absoluteProjectiveTupleHeight x`. -/
@[simp]
theorem absMulHeight_mk {x : ι → K} (hx : x ≠ 0) :
    (mk K x hx).absMulHeight = TauCeti.absoluteProjectiveTupleHeight x := by
  rw [absMulHeight_def, mulHeight_mk, TauCeti.absoluteProjectiveTupleHeight_eq]

/-- `p.absMulHeight` agrees with `TauCeti.absoluteProjectiveTupleHeight p.rep`. -/
theorem absMulHeight_eq_absoluteProjectiveTupleHeight (p : ℙ K (ι → K)) :
    p.absMulHeight = TauCeti.absoluteProjectiveTupleHeight p.rep := by
  conv_lhs => rw [← p.mk_rep]
  exact absMulHeight_mk p.rep_ne_zero

/-- The absolute multiplicative projective height is at least `1`. -/
theorem one_le_absMulHeight (p : ℙ K (ι → K)) : 1 ≤ p.absMulHeight :=
  Real.one_le_rpow p.one_le_mulHeight (by positivity)

/-- The absolute multiplicative projective height is strictly positive. -/
theorem absMulHeight_pos (p : ℙ K (ι → K)) : 0 < p.absMulHeight :=
  zero_lt_one.trans_le p.one_le_absMulHeight

/-- Exact degree-`d` scaling of `absMulHeight` under the canonical Veronese morphism
`Projectivization.veronese K d`. -/
@[simp]
theorem absMulHeight_veronese {M : ℕ} (d : ℕ) (p : ℙ K (Fin M → K)) :
    (veronese K d p).absMulHeight = p.absMulHeight ^ d := by
  have : NeZero M := ⟨fun h0 ↦ by subst h0; exact p.rep_ne_zero (Subsingleton.elim _ _)⟩
  rw [absMulHeight_def, absMulHeight_def, mulHeight_veronese,
    Real.rpow_pow_comm p.mulHeight_pos.le]

/-- `absMulHeight` is invariant under every ring homomorphism `f : K →+* L` between number fields
via `RingHom.mapProjective`. -/
@[simp]
theorem absMulHeight_mapProjective {L : Type*} [Field L] [NumberField L]
    (f : K →+* L) (p : ℙ K (ι → K)) :
    (f.mapProjective p).absMulHeight = p.absMulHeight := by
  induction p using Projectivization.ind with | h x hx => ?_
  rw [RingHom.mapProjective_mk, absMulHeight_mk, absMulHeight_mk,
    TauCeti.absoluteProjectiveTupleHeight_comp]

/-- `absMulHeight` is invariant under every number-field isomorphism `e : K ≃+* L` via
`RingHom.mapProjective`. -/
theorem absMulHeight_mapProjective_ringEquiv {L : Type*} [Field L] [NumberField L]
    (e : K ≃+* L) (p : ℙ K (ι → K)) :
    (e.toRingHom.mapProjective p).absMulHeight = p.absMulHeight :=
  absMulHeight_mapProjective e.toRingHom p

/-- Absolute multiplicative projective height satisfies the Northcott property over every number
field. -/
instance instNorthcottAbsMulHeight : Northcott (absMulHeight (K := K) (ι := ι)) where
  finite_le B := by
    by_cases hB : 0 ≤ B
    · refine (Northcott.finite_le (h := mulHeight (K := K) (ι := ι))
        (B ^ Module.finrank ℚ K)).subset fun p hp ↦ ?_
      change p.absMulHeight ≤ B at hp
      rw [absMulHeight_def] at hp
      have hpow := pow_le_pow_left₀ (Real.rpow_nonneg p.mulHeight_pos.le _) hp
        (Module.finrank ℚ K)
      rwa [Real.rpow_inv_natCast_pow p.mulHeight_pos.le Module.finrank_pos.ne'] at hpow
    · exact Set.finite_empty.subset fun p hp ↦ False.elim (hB (p.absMulHeight_pos.le.trans hp))

/-- **Northcott finiteness for `Projectivization.absMulHeight`**: over a number field `K`, only
finitely many points of `ℙ K (ι → K)` have absolute multiplicative height at most `B`. -/
theorem finite_absMulHeight_le (B : ℝ) :
    {p : ℙ K (ι → K) | p.absMulHeight ≤ B}.Finite :=
  Northcott.finite_le B

end AbsMulHeight

end Projectivization

namespace MvPolynomial

/-- Non-vacuity witness on $\mathbb{P}^1_{\mathbb{Q}}$: the zero locus of `⊥` in
`ℙ ℚ (Fin 2 → ℚ)` is nontrivial, witnessed by `[1 : 0]` and `[0 : 1]`. -/
theorem nontrivial_idealZeroLocus_bot_fin_two_rat :
    Nontrivial (Projectivization.idealZeroLocus (⊥ : Ideal (MvPolynomial (Fin 2) ℚ))) := by
  rw [Projectivization.idealZeroLocus_bot]
  refine Set.nontrivial_coe_sort.mpr
    ⟨Projectivization.mk ℚ ![(1 : ℚ), 0] (by simp), Set.mem_univ _,
      Projectivization.mk ℚ ![(0 : ℚ), 1] (by simp), Set.mem_univ _, fun h ↦ ?_⟩
  obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff ℚ _ _ _ _).mp h
  have h0 := congrFun hu 0
  have h1 := congrFun hu 1
  simp at h0 h1

end MvPolynomial
