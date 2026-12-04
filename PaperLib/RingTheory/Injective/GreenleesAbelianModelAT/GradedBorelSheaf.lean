module

public import PaperLib.AlgebraicTopology.ToricTopology.RationalTorusEulerLoc.BorelTateLocalization
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Ring.Submonoid.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Graded Borel Structure Sheaf and Relative Euler Localizations

This module constructs the bounded-degree (graded) rational Borel structure sheaf
`𝒪^{gr}_{ℱ/H}` over `ConnectedTorusSubgroup r`, proves basis-independent polynomial degree bounds
and flatness of inflation and relative Euler localizations, and establishes the localization tensor
cocycle across specialization chains `H₁ ≤ H₂ ≤ H₃`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.borelDegreeLe`: basis-independent polynomial
  degree filtration `R_K^{≤ d}` on `RationalBorelRing K`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.gradedBorelSubalgebra` and
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.GradedBorelProduct`: the bounded-degree Borel
  product ring `𝒪^{gr}_{ℱ/H}` over closed subgroups with identity component `H`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.gradedBorelProductInflation`: functorial
  inflation `𝒪^{gr}_{ℱ/H₂} →ₐ[ℚ] 𝒪^{gr}_{ℱ/H₁}` along `H₁ ≤ H₂`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.gradedRepEulerClass` and
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.gradedEulerSubmonoid`: relative representation
  Euler classes and multiplicative submonoids `ℰ_{H₂/H₁} ⊆ 𝒪^{gr}_{ℱ/H₁}`.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.gradedEulerLocalizationCocycleEquiv`:
  relative Euler localization tensor-product cocycle isomorphism across `H₁ ≤ H₂ ≤ H₃`.

## Main results

- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.finrank_borelDegreeLe` and
  `PaperLib.AlgebraicTopology.GreenleesRationalTorus.borelInflation_mvPolynomial_decomposition`:
  exact dimension `Nat.choose (d + K.codim) K.codim` and polynomial decomposition of inflation.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.gradedBorelProduct_flat`: flatness of
  `GradedBorelProduct H₁` over `GradedBorelProduct H₂` via inflation.
- `PaperLib.AlgebraicTopology.GreenleesRationalTorus.gradedEulerLocalization_flat`: flatness of
  relative Euler localizations `ℰ_{H₂/H₁}⁻¹ 𝒪^{gr}_{ℱ/H₁}` over `𝒪^{gr}_{ℱ/H₂}`.

## References

- J. P. C. Greenlees, *Rational `S¹`-equivariant stable homotopy theory*, Mem. Amer. Math. Soc.
  138 (1999), no. 661.
- J. P. C. Greenlees, *Rational torus-equivariant stable homotopy II: the algebra of the standard
  model*, J. Pure Appl. Algebra 216 (2012), 2541–2582.
-/

namespace PaperLib.AlgebraicTopology.GreenleesRationalTorus

open scoped TensorProduct

public section

/-! ### 1. Basis-Independent Polynomial Degree Filtration on `RationalBorelRing K` -/
section
variable {r : ℕ}

/-- The basis-independent `ℚ`-submodule `R_K^{≤ d} ⊆ R_K` of rational Borel classes of
polynomial degree at most `d`. -/
def borelDegreeLe (K : ClosedTorusSubgroup r) (d : ℕ) : Submodule ℚ (RationalBorelRing K) :=
  ⨆ n ≤ d, TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (quotientCharacterSpace K) n

theorem borelDegreeLe_def (K : ClosedTorusSubgroup r) (d : ℕ) : borelDegreeLe K d =
    ⨆ n ≤ d, TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (quotientCharacterSpace K) n := by rfl

theorem borelDegreeLe_mono (K : ClosedTorusSubgroup r) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    borelDegreeLe K d₁ ≤ borelDegreeLe K d₂ :=
  iSup₂_le fun n hn ↦ le_iSup₂_of_le n (hn.trans h) le_rfl

theorem homogeneousSubmodule_le_borelDegreeLe (K : ClosedTorusSubgroup r) {n d : ℕ} (h : n ≤ d) :
    TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ (quotientCharacterSpace K) n ≤
      borelDegreeLe K d := le_iSup₂_of_le n h le_rfl

theorem one_mem_borelDegreeLe (K : ClosedTorusSubgroup r) (d : ℕ) :
    (1 : RationalBorelRing K) ∈ borelDegreeLe K d :=
  homogeneousSubmodule_le_borelDegreeLe K (Nat.zero_le d) SetLike.GradedOne.one_mem

theorem algebraMap_mem_borelDegreeLe (K : ClosedTorusSubgroup r) (q : ℚ) (d : ℕ) :
    algebraMap ℚ (RationalBorelRing K) q ∈ borelDegreeLe K d := by
  rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ q (one_mem_borelDegreeLe K d)

theorem ι_mem_borelDegreeLe (K : ClosedTorusSubgroup r) (v : quotientCharacterSpace K) {d : ℕ}
    (hd : 1 ≤ d) : SymmetricAlgebra.ι ℚ (quotientCharacterSpace K) v ∈ borelDegreeLe K d :=
  homogeneousSubmodule_le_borelDegreeLe K hd
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℚ (quotientCharacterSpace K) v)

theorem borelEulerClass_mem_borelDegreeLe (K : ClosedTorusSubgroup r) (χ : CharacterLattice r)
    (hχ : χ ∈ characterAnnihilator r K.subgroup) {d : ℕ} (hd : 1 ≤ d) :
    borelEulerClass K χ hχ ∈ borelDegreeLe K d :=
  borelEulerClass_def K χ hχ ▸ ι_mem_borelDegreeLe K _ hd

/-- Multiplication on `R_K` is filtered: `R_K^{\le d₁} · R_K^{\le d₂} ⊆ R_K^{\le d₁ + d₂}`. -/
theorem mul_mem_borelDegreeLe (K : ClosedTorusSubgroup r) {d₁ d₂ : ℕ}
    {x y : RationalBorelRing K} (hx : x ∈ borelDegreeLe K d₁) (hy : y ∈ borelDegreeLe K d₂) :
    x * y ∈ borelDegreeLe K (d₁ + d₂) :=
  (iSup₂_le fun _ hn a ha ↦ (iSup₂_le fun _ hm _ hb ↦ homogeneousSubmodule_le_borelDegreeLe K
    (Nat.add_le_add hn hm) (SetLike.GradedMul.mul_mem ha hb) :
      borelDegreeLe K d₂ ≤ (borelDegreeLe K (d₁ + d₂)).comap (LinearMap.mulLeft ℚ a)) hy :
    borelDegreeLe K d₁ ≤ (borelDegreeLe K (d₁ + d₂)).comap (LinearMap.mulRight ℚ y)) hx

/-- Every element of `R_K` has some finite polynomial degree bound. -/
theorem exists_mem_borelDegreeLe (K : ClosedTorusSubgroup r) (x : RationalBorelRing K) :
    ∃ d : ℕ, x ∈ borelDegreeLe K d := by
  have htop : (⨆ d, borelDegreeLe K d) = ⊤ := eq_top_iff.mpr (by
    rw [← TauCeti.SymmetricAlgebra.iSup_homogeneousSubmodule_eq_top]
    exact iSup_le fun n ↦ le_trans (homogeneousSubmodule_le_borelDegreeLe K le_rfl)
      (le_iSup (borelDegreeLe K) n))
  exact (Submodule.mem_iSup_of_directed (borelDegreeLe K) fun d₁ d₂ ↦ ⟨max d₁ d₂,
    borelDegreeLe_mono K (le_max_left _ _), borelDegreeLe_mono K (le_max_right _ _)⟩).mp
    (htop ▸ trivial)

/-- Under any `ℚ`-basis `b` of `quotientCharacterSpace K`, `borelDegreeLe K d` maps onto
`MvPolynomial.restrictTotalDegree κ ℚ d`. -/
theorem map_borelDegreeLe_equivMvPolynomial {κ : Type*} (K : ClosedTorusSubgroup r)
    (b : Module.Basis κ ℚ (quotientCharacterSpace K)) (d : ℕ) :
    (borelDegreeLe K d).map (SymmetricAlgebra.equivMvPolynomial b).toLinearMap =
      MvPolynomial.restrictTotalDegree κ ℚ d := by
  rw [borelDegreeLe_def]; simp only [Submodule.map_iSup]
  refine le_antisymm (iSup₂_le fun n hn ↦ by
    rw [TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial]
    exact MvPolynomial.homogeneousSubmodule_le_restrictTotalDegree κ ℚ hn) ?_
  rw [MvPolynomial.restrictTotalDegree_eq_span, Submodule.span_le]; rintro _ ⟨s, hs, rfl⟩
  exact Submodule.mem_iSup_of_mem s.degree (Submodule.mem_iSup_of_mem hs (by
    rw [TauCeti.SymmetricAlgebra.map_homogeneousSubmodule_equivMvPolynomial]
    exact MvPolynomial.isHomogeneous_monomial (1 : ℚ) (rfl : s.degree = s.degree)))

/-- Basis-independent characterization: `x ∈ borelDegreeLe K d` iff for any `ℚ`-basis `b` of
`quotientCharacterSpace K`, `(SymmetricAlgebra.equivMvPolynomial b x).totalDegree ≤ d`. -/
theorem mem_borelDegreeLe_iff_equivMvPolynomial {κ : Type*} (K : ClosedTorusSubgroup r)
    (b : Module.Basis κ ℚ (quotientCharacterSpace K)) (d : ℕ) (x : RationalBorelRing K) :
    x ∈ borelDegreeLe K d ↔ (SymmetricAlgebra.equivMvPolynomial b x).totalDegree ≤ d := by
  rw [← MvPolynomial.mem_restrictTotalDegree, ← map_borelDegreeLe_equivMvPolynomial K b d]
  exact ⟨fun hx ↦ ⟨x, hx, rfl⟩,
    fun ⟨_, hy, hxy⟩ ↦ (SymmetricAlgebra.equivMvPolynomial b).injective hxy ▸ hy⟩

/-- Canonical linear equivalence `borelDegreeLe K d ≃ₗ[ℚ] MvPolynomial.restrictTotalDegree
(Fin K.codim) ℚ d`. -/
noncomputable def borelDegreeLeEquivRestrictTotalDegree (K : ClosedTorusSubgroup r) (d : ℕ) :
    borelDegreeLe K d ≃ₗ[ℚ] MvPolynomial.restrictTotalDegree (Fin K.codim) ℚ d :=
  let b := (Module.finBasis ℚ (quotientCharacterSpace K)).reindex
    (finCongr (finrank_quotientCharacterSpace K))
  let e := SymmetricAlgebra.equivMvPolynomial b
  LinearEquiv.ofLinearMap
    { toFun := fun x ↦ ⟨e x.1, (MvPolynomial.mem_restrictTotalDegree _ d (e x.1)).mpr
        ((mem_borelDegreeLe_iff_equivMvPolynomial K b d x.1).mp x.2)⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    { toFun := fun p ↦ ⟨e.symm p.1, (mem_borelDegreeLe_iff_equivMvPolynomial K b d _).mpr (by
        change (e (e.symm p.1)).totalDegree ≤ d; rw [e.apply_symm_apply]
        exact (MvPolynomial.mem_restrictTotalDegree _ d p.1).mp p.2)⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    (by ext p; simp) (by ext x; simp)

/-- Each degree-bounded piece `borelDegreeLe K d` is finite-dimensional over `ℚ`. -/
instance instModuleFiniteBorelDegreeLe (K : ClosedTorusSubgroup r) (d : ℕ) :
    Module.Finite ℚ (borelDegreeLe K d) :=
  have := Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree (Fin K.codim) ℚ d)
  Module.Finite.equiv (borelDegreeLeEquivRestrictTotalDegree K d).symm

/-- Exact `ℚ`-dimension of `borelDegreeLe K d`, depending only on `K.codim` and `d`. -/
theorem finrank_borelDegreeLe (K : ClosedTorusSubgroup r) (d : ℕ) :
    Module.finrank ℚ (borelDegreeLe K d) = (d + K.codim).choose K.codim := by
  rw [(borelDegreeLeEquivRestrictTotalDegree K d).finrank_eq,
    TauCeti.finrank_restrictTotalDegree (Fin K.codim) ℚ d, Fintype.card_fin]

/-- Degree-`0` elements of `R_K` are precisely scalar multiples of `1`. -/
theorem mem_borelDegreeLe_zero_iff (K : ClosedTorusSubgroup r) (x : RationalBorelRing K) :
    x ∈ borelDegreeLe K 0 ↔ ∃ q : ℚ, algebraMap ℚ (RationalBorelRing K) q = x := by
  refine ⟨fun hx ↦ ?_, fun ⟨q, hq⟩ ↦ hq ▸ algebraMap_mem_borelDegreeLe K q 0⟩
  let b := Module.finBasis ℚ (quotientCharacterSpace K)
  have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp
    (Nat.eq_zero_of_le_zero ((mem_borelDegreeLe_iff_equivMvPolynomial K b 0 x).mp hx))
  exact ⟨(SymmetricAlgebra.equivMvPolynomial b x).coeff 0,
    (SymmetricAlgebra.equivMvPolynomial b).injective (by rw [AlgEquiv.commutes]; exact hC.symm)⟩

end

private theorem exists_pos_nat_smul_eq_characterToRatVec {r : ℕ} (v : Fin r → ℚ) :
    ∃ (d : ℕ) (_ : 0 < d) (χ : CharacterLattice r), characterToRatVec χ = (d : ℚ) • v := by
  let d : ℕ := ∏ i : Fin r, (v i).den
  refine ⟨d, Finset.prod_pos fun i _ ↦ (v i).pos, fun i ↦ (d : ℤ) * (v i).num / ((v i).den : ℤ), ?_⟩
  ext i; obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun j : Fin r ↦ (v j).den) (Finset.mem_univ i)
  have hdiv : (d : ℤ) * (v i).num / ((v i).den : ℤ) = (k : ℤ) * (v i).num := by
    change ((∏ j : Fin r, (v j).den : ℕ) : ℤ) * (v i).num / ((v i).den : ℤ) = _
    rw [hk, Nat.cast_mul, mul_assoc,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr (Nat.ne_of_gt (v i).pos))]
  have hdq : (d : ℚ) = ((v i).den : ℚ) * (k : ℚ) := by
    change ((∏ j : Fin r, (v j).den : ℕ) : ℚ) = _; rw [hk, Nat.cast_mul]
  simp only [characterToRatVec_def, Pi.smul_apply, smul_eq_mul, hdiv, hdq, Int.cast_mul,
    Int.cast_natCast]
  calc (k : ℚ) * ((v i).num : ℚ) = (k : ℚ) * (v i * ((v i).den : ℚ)) := by rw [Rat.mul_den_eq_num]
    _ = ((v i).den : ℚ) * (k : ℚ) * v i := by ring

private theorem finrank_latticeRatSpan_le_of_subset {r : ℕ} (S : Submodule ℚ (Fin r → ℚ))
    (L : AddSubgroup (CharacterLattice r)) (hLS : ∀ χ ∈ L, characterToRatVec χ ∈ S) :
    latticeRank r L ≤ Module.finrank ℚ S := by
  let M (W : Submodule ℚ (Fin r → ℚ)) : AddSubgroup (CharacterLattice r) :=
    { carrier := { χ | characterToRatVec χ ∈ W }
      zero_mem' := by simp [characterToRatVec_zero]
      add_mem' := fun ha hb ↦ by
        change characterToRatVec (_ + _) ∈ W; rw [characterToRatVec_add]; exact W.add_mem ha hb
      neg_mem' := fun ha ↦ by
        change characterToRatVec (-_) ∈ W; rw [characterToRatVec_neg]; exact W.neg_mem ha }
  have hM_sat : ∀ W, IsSaturatedLattice r (M W) :=
    fun W ↦ isSaturatedLattice_iff.mpr fun χ n hn h ↦ by
    have hv : characterToRatVec χ = (n : ℚ)⁻¹ • characterToRatVec ((n : ℤ) • χ) := by
      ext i; simp [characterToRatVec_def, Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)]
    change characterToRatVec χ ∈ W; rw [hv]; exact W.smul_mem _ h
  have hM_strict : ∀ {W₁ W₂}, W₁ < W₂ → M W₁ < M W₂ := fun {W₁ W₂} hlt ↦
    lt_of_le_of_ne (fun _ h ↦ hlt.le h) fun heq ↦ hlt.ne (le_antisymm hlt.le fun v hv ↦ by
      obtain ⟨d, hd, χ, hχ⟩ := exists_pos_nat_smul_eq_characterToRatVec v
      have hχ1 : χ ∈ M W₁ := heq.symm ▸ (show characterToRatVec χ ∈ W₂ by
        rw [hχ]; exact W₂.smul_mem _ hv)
      rw [show v = (d : ℚ)⁻¹ • characterToRatVec χ by
        rw [hχ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)), one_smul]]
      exact W₁.smul_mem _ hχ1)
  have hmain : ∀ (d : ℕ) (W : Submodule ℚ (Fin r → ℚ)), r - Module.finrank ℚ W = d →
      latticeRank r (M W) ≤ Module.finrank ℚ W := fun d ↦ by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro W hd
      have hWle : Module.finrank ℚ W ≤ r := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_le W
      by_cases hlt : Module.finrank ℚ W < r
      · have hne : W ≠ ⊤ := fun htop ↦ by
          rw [htop, finrank_top, Module.finrank_fin_fun] at hlt; omega
        obtain ⟨v, hv⟩ : ∃ v, v ∉ W := by
          by_contra hall; push Not at hall; exact hne (eq_top_iff.mpr fun v _ ↦ hall v)
        set W' := W ⊔ Submodule.span ℚ {v}
        have hWlt : W < W' := lt_of_le_of_ne le_sup_left fun heq ↦
          hv (heq ▸ (le_sup_right : _ ≤ W') (Submodule.subset_span (Set.mem_singleton v)))
        have hMlt := hM_strict hWlt
        have hrk_lt : latticeRank r (M W) < latticeRank r (M W') :=
          lt_of_le_of_ne (latticeRank_mono hMlt.le) fun heq ↦
            hMlt.ne (eq_of_le_of_latticeRank_eq_of_isSaturated hMlt.le heq (hM_sat W))
        have hfin_lt : Module.finrank ℚ W < Module.finrank ℚ W' :=
          Submodule.finrank_lt_finrank_of_lt hWlt
        have hfin_add : Module.finrank ℚ W' + Module.finrank ℚ ↥(W ⊓ Submodule.span ℚ {v}) =
            Module.finrank ℚ W + Module.finrank ℚ (Submodule.span ℚ ({v} : Set (Fin r → ℚ))) :=
          Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span ℚ {v})
        have hspan1 : Module.finrank ℚ (Submodule.span ℚ ({v} : Set (Fin r → ℚ))) ≤ 1 :=
          finrank_span_le_card {v} |>.trans (by simp)
        have hih := ih (r - Module.finrank ℚ W') (by omega) W' rfl; omega
      · exact (latticeRank_le r (M W)).trans (by omega)
  exact le_trans (latticeRank_mono hLS) (hmain _ S rfl)

/-- The rational character space `V_L` is spanned over `ℚ` by the images of `L^⊥`. -/
theorem quotientCharacterSpace_eq_span_characters {r : ℕ} (L : ClosedTorusSubgroup r) :
    Submodule.span ℚ (Set.range fun χ : characterAnnihilator r L.subgroup ↦
      (⟨characterToRatVec χ.1, mem_quotientCharacterSpace_of_mem χ.2⟩ :
        quotientCharacterSpace L)) = ⊤ := by
  let S := Submodule.span ℚ
    (Set.range fun χ : characterAnnihilator r L.subgroup ↦ characterToRatVec χ.1)
  have hS_le : S ≤ quotientCharacterSpace L :=
    Submodule.span_le.mpr (by rintro _ ⟨χ, rfl⟩; exact mem_quotientCharacterSpace_of_mem χ.2)
  have hS_eq : S = quotientCharacterSpace L := Submodule.eq_of_le_of_finrank_eq hS_le
    (le_antisymm (Submodule.finrank_mono hS_le) (by
      rw [quotientCharacterSpace_def, ← latticeRank_def]
      exact finrank_latticeRatSpan_le_of_subset S _ fun χ hχ ↦ Submodule.subset_span ⟨⟨χ, hχ⟩,
        rfl⟩))
  apply Submodule.eq_top_of_finrank_eq
  rw [← Submodule.finrank_map_subtype_eq (quotientCharacterSpace L), Submodule.map_span,
    ← Set.range_comp]; change Module.finrank ℚ S = _; rw [hS_eq]

private theorem borelInflation_ι {r : ℕ} {K L : ClosedTorusSubgroup r} (h : K ≤ L)
    (v : quotientCharacterSpace L) :
    borelInflation h (SymmetricAlgebra.ι ℚ (quotientCharacterSpace L) v) =
      SymmetricAlgebra.ι ℚ (quotientCharacterSpace K)
        (Submodule.inclusion (quotientCharacterSpace_anti h) v) := by
  have hlin : (borelInflation h).toLinearMap.comp (SymmetricAlgebra.ι ℚ _) =
      (SymmetricAlgebra.ι ℚ _).comp (Submodule.inclusion (quotientCharacterSpace_anti h)) := by
    apply LinearMap.ext_on (quotientCharacterSpace_eq_span_characters L)
    rintro _ ⟨χ, rfl⟩
    change borelInflation h (SymmetricAlgebra.ι ℚ (quotientCharacterSpace L)
      ⟨characterToRatVec χ.1, mem_quotientCharacterSpace_of_mem χ.2⟩) = _
    rw [← borelEulerClass_def L χ.1 χ.2, borelInflation_eulerClass, borelEulerClass_def]; rfl
  exact LinearMap.congr_fun hlin v

/-- Under `borelInflation h : R_L →ₐ[ℚ] R_K` for `K ≤ L`, `R_K` is a polynomial ring over `R_L`
in `K.codim - L.codim` variables, with coefficients of degree at most `d - |α|` in `R_L` for
every element of `borelDegreeLe K d`. -/
theorem borelInflation_mvPolynomial_decomposition {r : ℕ} {K L : ClosedTorusSubgroup r}
    (h : K ≤ L) :
    ∃ (Φ : RationalBorelRing K ≃ₐ[ℚ]
        MvPolynomial (Fin (K.codim - L.codim)) (RationalBorelRing L)),
      (∀ y : RationalBorelRing L, Φ (borelInflation h y) = MvPolynomial.C y) ∧
      (∀ (d : ℕ) (x : RationalBorelRing K), x ∈ borelDegreeLe K d ↔
        (∀ α : Fin (K.codim - L.codim) →₀ ℕ,
          (α.degree ≤ d → (Φ x).coeff α ∈ borelDegreeLe L (d - α.degree)) ∧
          (d < α.degree → (Φ x).coeff α = 0))) := by
  set c := K.codim - L.codim; let incl := Submodule.inclusion (quotientCharacterSpace_anti h)
  obtain ⟨U, hWU⟩ := Submodule.exists_isCompl (LinearMap.range incl)
  have hfinL : Module.finrank ℚ (LinearMap.range incl) = L.codim := by
    rw [← finrank_quotientCharacterSpace L]
    exact (LinearEquiv.ofInjective incl (Submodule.inclusion_injective _)).finrank_eq.symm
  have hfinU : Module.finrank ℚ U = c := by
    have hsum := Submodule.finrank_add_eq_of_isCompl hWU
    rw [hfinL, finrank_quotientCharacterSpace K] at hsum; omega
  have : Module.Free ℚ U := Module.Free.of_divisionRing ℚ U
  let bL := (Module.finBasis ℚ (quotientCharacterSpace L)).reindex
    (finCongr (finrank_quotientCharacterSpace L))
  let bU := (Module.finBasis ℚ U).reindex (finCongr hfinU)
  let eWU := (LinearEquiv.prodCongr (LinearEquiv.refl ℚ U)
    (LinearEquiv.ofInjective incl (Submodule.inclusion_injective _))).trans
    (Submodule.prodEquivOfIsCompl U _ hWU.symm)
  let bK := (bU.prod bL).map eWU
  let eK := SymmetricAlgebra.equivMvPolynomial bK; let eL := SymmetricAlgebra.equivMvPolynomial bL
  let Φ := eK.trans ((MvPolynomial.sumAlgEquiv ℚ (Fin c) (Fin L.codim)).trans
    (MvPolynomial.mapAlgEquiv (Fin c) eL.symm))
  refine ⟨Φ, ?_, ?_⟩
  · have hAlg : Φ.toAlgHom.comp (borelInflation h) =
        IsScalarTower.toAlgHom ℚ (RationalBorelRing L) (MvPolynomial (Fin c) (RationalBorelRing L))
          := by
      apply SymmetricAlgebra.algHom_ext; apply bL.ext; intro j
      have hbK_inr : bK (Sum.inr j) = incl (bL j) := by simp [bK, eWU, incl]
      change Φ (borelInflation h (SymmetricAlgebra.ι ℚ _ (bL j))) = MvPolynomial.C _
      rw [borelInflation_ι h (bL j), ← hbK_inr]
      simp only [Φ, eK, eL, AlgEquiv.trans_apply, SymmetricAlgebra.equivMvPolynomial_ι_apply,
        MvPolynomial.sumAlgEquiv_X_inr, MvPolynomial.mapAlgEquiv_apply, MvPolynomial.map_C]
      exact congrArg MvPolynomial.C (SymmetricAlgebra.equivMvPolynomial_symm_X bL j)
    exact fun y ↦ AlgHom.congr_fun hAlg y
  · intro d x; rw [mem_borelDegreeLe_iff_equivMvPolynomial K bK d x]; set p := eK x
    have hsum_coeff : ∀ (q : MvPolynomial (Fin c ⊕ Fin L.codim) ℚ) α β,
        ((MvPolynomial.sumAlgEquiv ℚ (Fin c) (Fin L.codim) q).coeff α).coeff β =
          q.coeff (α.sumElim β) := fun q α β ↦ by
      induction q using MvPolynomial.induction_on' with
      | monomial s k =>
        have hmon : MvPolynomial.sumAlgEquiv ℚ (Fin c) (Fin L.codim) (MvPolynomial.monomial s k) =
            MvPolynomial.monomial (Finsupp.sumFinsuppAddEquivProdFinsupp s).1
              (MvPolynomial.monomial (Finsupp.sumFinsuppAddEquivProdFinsupp s).2 k) := by
          rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.sumAlgEquiv_C_inl,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), map_prod, Fintype.prod_sum_type]
          simp only [map_pow, MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.sumAlgEquiv_X_inr]
          simp_rw [show ∀ j, (MvPolynomial.C (MvPolynomial.X j) :
              MvPolynomial (Fin c) (MvPolynomial (Fin L.codim) ℚ)) ^ s (Sum.inr j) =
              MvPolynomial.C (MvPolynomial.X j ^ s (Sum.inr j)) from fun _ ↦ (map_pow _ _ _).symm]
          rw [← map_prod (MvPolynomial.C : MvPolynomial (Fin L.codim) ℚ →+* _),
            MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
          simp only [Finsupp.fst_sumFinsuppAddEquivProdFinsupp,
            Finsupp.snd_sumFinsuppAddEquivProdFinsupp, map_mul]; ring
        rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        have hs_iff : s = α.sumElim β ↔ (Finsupp.sumFinsuppAddEquivProdFinsupp s).1 = α ∧
            (Finsupp.sumFinsuppAddEquivProdFinsupp s).2 = β :=
          ⟨by rintro rfl; constructor <;> ext i <;> simp, fun ⟨h1, h2⟩ ↦ by
            ext u; cases u with
            | inl i => simpa using congrArg (fun f ↦ f i) h1
            | inr j => simpa using congrArg (fun f ↦ f j) h2⟩
        split_ifs with h1 h2 h3
        · rw [MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr fun hn ↦ absurd (hs_iff.mp h2).2 hn]
        · rw [MvPolynomial.coeff_monomial,
            ite_eq_right_iff.mpr fun hp ↦ absurd (hs_iff.mpr ⟨h1, hp⟩) h2]
        · exact absurd (hs_iff.mp h3).1 h1
        · rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      | add _ _ ih₁ ih₂ =>
        rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂]
    have hcoeff : ∀ α β, (eL ((Φ x).coeff α)).coeff β = p.coeff (α.sumElim β) := fun α β ↦ by
      change (eL ((MvPolynomial.map (eL.symm : MvPolynomial (Fin L.codim) ℚ →+* _)
        (MvPolynomial.sumAlgEquiv ℚ _ _ p)).coeff α)).coeff β = _
      rw [MvPolynomial.coeff_map, show eL ((eL.symm : MvPolynomial (Fin L.codim) ℚ →+* _)
        ((MvPolynomial.sumAlgEquiv ℚ _ _ p).coeff α)) = _ from eL.apply_symm_apply _]
      exact hsum_coeff p α β
    have hdeg_split : ∀ (α : Fin c →₀ ℕ) (β : Fin L.codim →₀ ℕ),
        (α.sumElim β).degree = α.degree + β.degree := fun α β ↦ by
      have hsum : ∀ {ι : Type} [Fintype ι] (f : ι →₀ ℕ), f.degree = ∑ i : ι, f i := fun f ↦ by
        rw [Finsupp.degree_apply]; exact Finsupp.sum_fintype f (fun _ n ↦ n) (fun _ ↦ rfl)
      rw [hsum (α.sumElim β), hsum α, hsum β, Fintype.sum_sum_type]; simp
    refine ⟨fun hp α ↦ ⟨fun hα ↦ ?_, fun hα ↦ ?_⟩, fun hαβ ↦ ?_⟩
    · rw [mem_borelDegreeLe_iff_equivMvPolynomial L bL (d - α.degree), MvPolynomial.totalDegree,
        Finset.sup_le_iff]; intro β hβ
      have hs_le : (α.sumElim β).degree ≤ d := le_trans (MvPolynomial.le_totalDegree
        (MvPolynomial.mem_support_iff.mpr (hcoeff α β ▸ MvPolynomial.mem_support_iff.mp hβ))) hp
      change β.degree ≤ d - α.degree; rw [hdeg_split] at hs_le; omega
    · apply eL.injective; rw [map_zero]; ext β
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hcoeff α β]; by_contra hne
      have hs_le : (α.sumElim β).degree ≤ d :=
        le_trans (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)) hp
      rw [hdeg_split] at hs_le; omega
    · rw [MvPolynomial.totalDegree, Finset.sup_le_iff]; intro s hs
      set α := (Finsupp.sumFinsuppAddEquivProdFinsupp s).1
      set β := (Finsupp.sumFinsuppAddEquivProdFinsupp s).2
      have hs_eq : s = α.sumElim β := by ext u; cases u <;> simp [α, β]
      have hne : (eL ((Φ x).coeff α)).coeff β ≠ 0 := by
        rw [hcoeff α β, ← hs_eq]; exact MvPolynomial.mem_support_iff.mp hs
      have hα_le : α.degree ≤ d := by
        by_contra hgt; push Not at hgt
        rw [(hαβ α).2 hgt, map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hne
        exact hne rfl
      have hβ_le : β.degree ≤ d - α.degree := le_trans (MvPolynomial.le_totalDegree
        (MvPolynomial.mem_support_iff.mpr hne))
        ((mem_borelDegreeLe_iff_equivMvPolynomial L bL (d - α.degree) _).mp ((hαβ α).1 hα_le))
      change s.degree ≤ d; rw [hs_eq, hdeg_split]; omega

/-- Inflation preserves and reflects the polynomial degree filtration `borelDegreeLe`. -/
theorem borelInflation_mem_borelDegreeLe_iff {r : ℕ} {K L : ClosedTorusSubgroup r} (h : K ≤ L)
    {d : ℕ} {x : RationalBorelRing L} :
    borelInflation h x ∈ borelDegreeLe K d ↔ x ∈ borelDegreeLe L d := by
  obtain ⟨Φ, hC, hdeg⟩ := borelInflation_mvPolynomial_decomposition h
  rw [hdeg d (borelInflation h x), hC x]
  refine ⟨fun hall ↦ by simpa [MvPolynomial.coeff_C] using (hall 0).1 (by simp),
    fun hx α ↦ ⟨fun _ ↦ ?_, fun hlt ↦ ?_⟩⟩
  · by_cases hα : α = 0
    · subst hα; simpa [MvPolynomial.coeff_C] using hx
    · simp [MvPolynomial.coeff_C, Ne.symm hα]
  · simp [MvPolynomial.coeff_C, Ne.symm (show α ≠ 0 by rintro rfl; simp at hlt)]

theorem borelInflation_mem_borelDegreeLe {r : ℕ} {K L : ClosedTorusSubgroup r} (h : K ≤ L)
    {d : ℕ} {x : RationalBorelRing L} (hx : x ∈ borelDegreeLe L d) :
    borelInflation h x ∈ borelDegreeLe K d :=
  (borelInflation_mem_borelDegreeLe_iff h).mpr hx

/-! ### 2. Bounded-Degree Borel Structure Sheaf `𝒪^{gr}_{ℱ/H}` and Flatness of Inflation -/
/-- The bounded-degree subalgebra `𝒪^{gr}_{ℱ/H} ⊆ ∏_{K⁰ = H} R_K` consisting of families with a
uniform polynomial degree bound across all closed subgroups `K` with identity component `H`. -/
def gradedBorelSubalgebra {r : ℕ} (H : ConnectedTorusSubgroup r) :
    Subalgebra ℚ (ConnectedComponentBorelProduct H) where
  carrier := { f | ∃ d : ℕ, ∀ K, f K ∈ borelDegreeLe K.1 d }
  mul_mem' := fun ⟨df, hf⟩ ⟨dg, hg⟩ ↦ ⟨df + dg, fun K ↦ mul_mem_borelDegreeLe K.1 (hf K) (hg K)⟩
  add_mem' := fun ⟨df, hf⟩ ⟨dg, hg⟩ ↦ ⟨max df dg, fun K ↦ add_mem
    (borelDegreeLe_mono K.1 (le_max_left _ _) (hf K))
    (borelDegreeLe_mono K.1 (le_max_right _ _) (hg K))⟩
  one_mem' := ⟨0, fun K ↦ one_mem_borelDegreeLe K.1 0⟩; zero_mem' := ⟨0, fun _ ↦ zero_mem _⟩
  algebraMap_mem' q := ⟨0, fun K ↦ algebraMap_mem_borelDegreeLe K.1 q 0⟩

/-- The graded (bounded-degree) rational Borel product ring `𝒪^{gr}_{ℱ/H}` at `H ∈ 𝒞(T^r)`. -/
abbrev GradedBorelProduct {r : ℕ} (H : ConnectedTorusSubgroup r) : Type := gradedBorelSubalgebra H

section
variable {r : ℕ} {H : ConnectedTorusSubgroup r}
theorem mem_gradedBorelSubalgebra_iff {f : ConnectedComponentBorelProduct H} :
    f ∈ gradedBorelSubalgebra H ↔ ∃ d : ℕ, ∀ K, f K ∈ borelDegreeLe K.1 d := by rfl

/-- Closed subgroups `K ≤ T^r` sharing a fixed connected identity component `H`. -/
abbrev ComponentTorusSubgroup {r : ℕ} (H : ConnectedTorusSubgroup r) :=
  { K : ClosedTorusSubgroup r // K.identityComponent = H.1 }

/-- Evaluation homomorphism `𝒪^{gr}_{ℱ/H} →ₐ[ℚ] R_K` at a subgroup `K` with `K⁰ = H`. -/
def gradedBorelEval (K : ComponentTorusSubgroup H) :
    GradedBorelProduct H →ₐ[ℚ] RationalBorelRing K.1 where
  toFun f := f.1 K
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl; commutes' _ := rfl

@[simp] theorem gradedBorelEval_apply (K : ComponentTorusSubgroup H) (f : GradedBorelProduct H) :
    gradedBorelEval K f = f.1 K := by rfl

/-- Central idempotent `e_U ∈ 𝒪^{gr}_{ℱ/H}` supported on a subset `U` of `{K // K⁰ = H}`. -/
noncomputable def gradedBorelSetIdempotent (U : Set (ComponentTorusSubgroup H)) :
    GradedBorelProduct H :=
  ⟨fun K ↦ by classical exact if K ∈ U then 1 else 0, ⟨0, fun K ↦ by
    classical by_cases hK : K ∈ U <;> simp [hK, one_mem_borelDegreeLe]⟩⟩

theorem gradedBorelSetIdempotent_apply (U : Set (ComponentTorusSubgroup H))
    (K : ComponentTorusSubgroup H) :
    (gradedBorelSetIdempotent U).1 K = by classical exact if K ∈ U then 1 else 0 := by rfl

/-- Component central idempotent `e_K ∈ 𝒪^{gr}_{ℱ/H}` supported at a single `K` with `K⁰ = H`. -/
noncomputable def gradedBorelIdempotent (K : ComponentTorusSubgroup H) : GradedBorelProduct H :=
  gradedBorelSetIdempotent {K}

@[simp] theorem gradedBorelIdempotent_self (K : ComponentTorusSubgroup H) :
    (gradedBorelIdempotent K).1 K = 1 := by
  classical simp [gradedBorelIdempotent, gradedBorelSetIdempotent]

@[simp] theorem gradedBorelIdempotent_ne {K K' : ComponentTorusSubgroup H} (hne : K' ≠ K) :
    (gradedBorelIdempotent K).1 K' = 0 := by
  classical simp [gradedBorelIdempotent, gradedBorelSetIdempotent, hne]

@[simp] theorem gradedBorelIdempotent_mul_self (K : ComponentTorusSubgroup H) :
    gradedBorelIdempotent K * gradedBorelIdempotent K = gradedBorelIdempotent K := by
  ext K'; rcases eq_or_ne K' K with rfl | h <;> simp [*]

theorem gradedBorelIdempotent_mul_of_ne {K₁ K₂ : ComponentTorusSubgroup H} (hne : K₁ ≠ K₂) :
    gradedBorelIdempotent K₁ * gradedBorelIdempotent K₂ = 0 := by
  ext K'; rcases eq_or_ne K' K₁ with rfl | h <;> simp [*]

/-- Single-component embedding `R_K → 𝒪^{gr}_{ℱ/H}` supported at `K` with `K⁰ = H`. -/
noncomputable def gradedBorelSingle (K : ComponentTorusSubgroup H) (a : RationalBorelRing K.1) :
    GradedBorelProduct H :=
  ⟨fun K' ↦ by classical exact if h : K' = K then h ▸ a else 0, by
    obtain ⟨d, hd⟩ := exists_mem_borelDegreeLe K.1 a
    exact ⟨d, fun K' ↦ by classical rcases eq_or_ne K' K with rfl | h <;> simp [*]⟩⟩

@[simp] theorem gradedBorelSingle_self (K : ComponentTorusSubgroup H) (a : RationalBorelRing K.1) :
    (gradedBorelSingle K a).1 K = a := by classical simp [gradedBorelSingle]

@[simp] theorem gradedBorelSingle_ne {K K' : ComponentTorusSubgroup H} (hne : K' ≠ K)
    (a : RationalBorelRing K.1) :
    (gradedBorelSingle K a).1 K' = 0 := by classical simp [gradedBorelSingle, hne]

@[simp] theorem gradedBorelSingle_zero (K : ComponentTorusSubgroup H) :
    gradedBorelSingle K 0 = 0 := by ext K'; rcases eq_or_ne K' K with rfl | h <;> simp [*]

@[simp] theorem gradedBorelSingle_one (K : ComponentTorusSubgroup H) :
    gradedBorelSingle K 1 = gradedBorelIdempotent K := by
  ext K'; rcases eq_or_ne K' K with rfl | h <;> simp [*]

theorem gradedBorelSingle_add (K : ComponentTorusSubgroup H) (a b : RationalBorelRing K.1) :
    gradedBorelSingle K (a + b) = gradedBorelSingle K a + gradedBorelSingle K b := by
  ext K'; rcases eq_or_ne K' K with rfl | h <;> simp [*]

theorem gradedBorelSingle_mul (K : ComponentTorusSubgroup H) (a b : RationalBorelRing K.1) :
    gradedBorelSingle K (a * b) = gradedBorelSingle K a * gradedBorelSingle K b := by
  ext K'; rcases eq_or_ne K' K with rfl | h <;> simp [*]

theorem gradedBorelSingle_mul_eq_idempotent_mul (K : ComponentTorusSubgroup H)
    (f : GradedBorelProduct H) :
    gradedBorelSingle K (f.1 K) = gradedBorelIdempotent K * f := by
  ext K'; rcases eq_or_ne K' K with rfl | h <;> simp [*]

end

private abbrev liftComp {r : ℕ} {H₁ H₂ : ConnectedTorusSubgroup r} (h : H₁.1 ≤ H₂.1)
    (K : { K : ClosedTorusSubgroup r // K.identityComponent = H₁.1 }) :
    { M : ClosedTorusSubgroup r // M.identityComponent = H₂.1 } :=
  ⟨K.1 ⊔ H₂.1, by
    rw [ClosedTorusSubgroup.identityComponent_sup, K.2,
      (ClosedTorusSubgroup.isConnected_def H₂.1).mp H₂.2, sup_eq_right.mpr h]⟩

private theorem borelInflation_congr_eval {r : ℕ} {H : ConnectedTorusSubgroup r}
    {K : ClosedTorusSubgroup r} {M₁ M₂ : { M : ClosedTorusSubgroup r // M.identityComponent = H.1 }}
    (hsub : M₁ = M₂) (h₁ : K ≤ M₁.1) (h₂ : K ≤ M₂.1) (f : GradedBorelProduct H) :
    borelInflation h₁ (f.1 M₁) = borelInflation h₂ (f.1 M₂) := by subst hsub; rfl

/-- Functorial inflation homomorphism `𝒪^{gr}_{ℱ/H₂} →ₐ[ℚ] 𝒪^{gr}_{ℱ/H₁}` for `H₁ ≤ H₂`
connected, restricting `borelProductInflation h` to bounded-degree elements. -/
def gradedBorelProductInflation {r : ℕ} {H₁ H₂ : ConnectedTorusSubgroup r} (h : H₁.1 ≤ H₂.1) :
    GradedBorelProduct H₂ →ₐ[ℚ] GradedBorelProduct H₁ where
  toFun f := ⟨borelProductInflation h f.1, let ⟨d, hd⟩ := f.2; ⟨d, fun K ↦ by
    rw [borelProductInflation_apply]
    exact borelInflation_mem_borelDegreeLe (le_sup_left : K.1 ≤ K.1 ⊔ H₂.1) (hd (liftComp h K))⟩⟩
  map_one' := Subtype.ext (map_one _); map_zero' := Subtype.ext (map_zero _)
  map_mul' f g := Subtype.ext (map_mul _ f.1 g.1); map_add' f g := Subtype.ext (map_add _ f.1 g.1)
  commutes' q := Subtype.ext (AlgHom.commutes _ q)

theorem gradedBorelProductInflation_eval {r : ℕ} {H₁ H₂ : ConnectedTorusSubgroup r}
    (h : H₁.1 ≤ H₂.1) (f : GradedBorelProduct H₂)
    (K : { K : ClosedTorusSubgroup r // K.identityComponent = H₁.1 }) :
    gradedBorelEval K (gradedBorelProductInflation h f) =
      borelInflation (le_sup_left : K.1 ≤ K.1 ⊔ H₂.1)
        (gradedBorelEval ⟨K.1 ⊔ H₂.1, by
          rw [ClosedTorusSubgroup.identityComponent_sup, K.2,
            (ClosedTorusSubgroup.isConnected_def H₂.1).mp H₂.2, sup_eq_right.mpr h]⟩ f) :=
  borelProductInflation_apply h f.1 K

@[simp] theorem gradedBorelProductInflation_refl {r : ℕ} (H : ConnectedTorusSubgroup r) :
    gradedBorelProductInflation (le_refl H.1) = AlgHom.id ℚ (GradedBorelProduct H) := by
  ext f K; change gradedBorelEval K (gradedBorelProductInflation (le_refl H.1) f) = f.1 K
  rw [gradedBorelProductInflation_eval, gradedBorelEval_apply]
  have hsub : liftComp (le_refl H.1) K = K :=
    Subtype.ext (sup_eq_left.mpr (by have h := K.1.identityComponent_le; rwa [K.2] at h))
  rw [borelInflation_congr_eval hsub (le_sup_left : K.1 ≤ K.1 ⊔ H.1) (le_refl K.1) f,
    borelInflation_refl, AlgHom.id_apply]

theorem gradedBorelProductInflation_comp {r : ℕ} {H₁ H₂ H₃ : ConnectedTorusSubgroup r}
    (h₁₂ : H₁.1 ≤ H₂.1) (h₂₃ : H₂.1 ≤ H₃.1) :
    (gradedBorelProductInflation h₁₂).comp (gradedBorelProductInflation h₂₃) =
      gradedBorelProductInflation (le_trans h₁₂ h₂₃) := by
  ext f K
  change gradedBorelEval K (gradedBorelProductInflation h₁₂ (gradedBorelProductInflation h₂₃ f)) =
    gradedBorelEval K (gradedBorelProductInflation (le_trans h₁₂ h₂₃) f)
  rw [gradedBorelProductInflation_eval, gradedBorelProductInflation_eval,
    gradedBorelProductInflation_eval, gradedBorelEval_apply, gradedBorelEval_apply]
  have hsub : liftComp h₂₃ (liftComp h₁₂ K) = liftComp (le_trans h₁₂ h₂₃) K :=
    Subtype.ext (by simp [sup_assoc, sup_eq_right.mpr h₂₃])
  exact (AlgHom.congr_fun (borelInflation_comp (le_sup_left : K.1 ≤ K.1 ⊔ H₂.1)
    (le_sup_left : K.1 ⊔ H₂.1 ≤ (K.1 ⊔ H₂.1) ⊔ H₃.1))
    (f.1 (liftComp h₂₃ (liftComp h₁₂ K)))).trans (borelInflation_congr_eval hsub _ _ f)

private theorem exists_lift_sup_eq {r : ℕ} {H₁ H₂ : ConnectedTorusSubgroup r} (h : H₁.1 ≤ H₂.1)
    (M : { M : ClosedTorusSubgroup r // M.identityComponent = H₂.1 }) :
    ∃ K : { K : ClosedTorusSubgroup r // K.identityComponent = H₁.1 }, K.1 ⊔ H₂.1 = M.1 := by
  rcases M with ⟨M, hM⟩
  let L₁ := (characterAnnihilator r H₁.1.subgroup).toIntSubmodule
  let L₂' := (characterAnnihilator r H₂.1.subgroup).toIntSubmodule.comap L₁.subtype
  have : Module.IsTorsionFree ℤ (L₁ ⧸ L₂') :=
    Module.isTorsionFree_iff_smul_eq_zero.mpr fun n q hnq ↦ by
      by_cases hn : n = 0
      · exact Or.inl hn
      · right; induction q using Submodule.Quotient.induction_on with
        | _ x =>
          have hmem : n • x ∈ L₂' := by rw [← Submodule.Quotient.mk_eq_zero]; simpa using hnq
          have h2 : n • x.1 ∈ characterAnnihilator r H₂.1.subgroup := hmem
          have hnat : (n.natAbs : ℤ) • x.1 ∈ characterAnnihilator r H₂.1.subgroup := by
            rcases Int.natAbs_eq n with heq | heq
            · rwa [← heq]
            · rw [show (n.natAbs : ℤ) • x.1 = -(n • x.1) by rw [← neg_smul]; congr 1; omega]
              exact (characterAnnihilator r H₂.1.subgroup).neg_mem h2
          exact (Submodule.Quotient.mk_eq_zero L₂').mpr ((isSaturatedLattice_iff.mp
            ((ClosedTorusSubgroup.isConnected_iff_isSaturated H₂.1).mp H₂.2))
            x.1 n.natAbs (Int.natAbs_pos.mpr hn) hnat)
  have : Module.Free ℤ (L₁ ⧸ L₂') := Module.free_of_finite_type_torsion_free'
  obtain ⟨sec, hsec⟩ :=
    LinearMap.exists_rightInverse_of_surjective L₂'.mkQ (Submodule.range_mkQ L₂')
  let C : AddSubgroup (CharacterLattice r) := ((LinearMap.range sec).map L₁.subtype).toAddSubgroup
  have hC_le : C ≤ characterAnnihilator r H₁.1.subgroup := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hC_inf : characterAnnihilator r H₂.1.subgroup ⊓ C = ⊥ :=
    eq_bot_iff.mpr fun _ ⟨h2, ⟨_, ⟨q, hqx⟩, hxq⟩⟩ ↦ by
      subst hqx; subst hxq
      have hq0 : q = 0 := by
        simpa [(Submodule.Quotient.mk_eq_zero L₂').mpr h2] using (LinearMap.congr_fun hsec q).symm
      simp [hq0]
  have hC_sup : characterAnnihilator r H₂.1.subgroup ⊔ C = characterAnnihilator r H₁.1.subgroup :=
    le_antisymm (sup_le (characterAnnihilator_anti h) hC_le) fun χ hχ1 ↦ by
      let x : L₁ := ⟨χ, hχ1⟩; let c : L₁ := sec (L₂'.mkQ x)
      have hdiff : x - c ∈ L₂' := (Submodule.Quotient.mk_eq_zero L₂').mp (by
        change L₂'.mkQ (x - c) = 0
        rw [map_sub, show L₂'.mkQ c = L₂'.mkQ x from LinearMap.congr_fun hsec _, sub_self])
      rw [show χ = (x.1 - c.1) + c.1 by abel]
      exact AddSubgroup.add_mem_sup hdiff ⟨c, ⟨L₂'.mkQ x, rfl⟩, rfl⟩
  let K := ClosedTorusSubgroup.ofCharacterSubgroup r (characterAnnihilator r M.subgroup ⊔ C)
  have hKchar : characterAnnihilator r K.subgroup = characterAnnihilator r M.subgroup ⊔ C := by
    simp [K, (torusSubgroup_characterLattice_duality r).2.1]
  have hM_le : characterAnnihilator r M.subgroup ≤ characterAnnihilator r H₂.1.subgroup := by
    rw [← hM, ClosedTorusSubgroup.characterAnnihilator_identityComponent]
    exact le_latticeSaturation r _
  refine ⟨⟨K, (torusSubgroupCharacterOrderIso r).injective (OrderDual.ofDual.injective ?_)⟩,
    (torusSubgroupCharacterOrderIso r).injective (OrderDual.ofDual.injective ?_)⟩
  · simp only [torusSubgroupCharacterOrderIso_apply,
      ClosedTorusSubgroup.characterAnnihilator_identityComponent, hKchar]
    refine le_antisymm (((isSaturatedLattice_def r _).mp
        ((ClosedTorusSubgroup.isConnected_iff_isSaturated H₁.1).mp H₁.2)) ▸
        latticeSaturation_mono (sup_le (le_trans hM_le (characterAnnihilator_anti h)) hC_le)) ?_
    rw [← hC_sup]; refine sup_le ?_ (le_trans le_sup_right (le_latticeSaturation r _))
    rw [← hM, ClosedTorusSubgroup.characterAnnihilator_identityComponent]
    exact latticeSaturation_mono le_sup_left
  · simp only [torusSubgroupCharacterOrderIso_apply, ClosedTorusSubgroup.characterAnnihilator_sup,
      hKchar]
    refine le_antisymm (fun χ ⟨hsup, h2⟩ ↦ ?_) (le_inf le_sup_left hM_le)
    obtain ⟨m, hm, c, hc, rfl⟩ := AddSubgroup.mem_sup.mp hsup
    have hc2 : c ∈ characterAnnihilator r H₂.1.subgroup := by
      simpa using (characterAnnihilator r H₂.1.subgroup).sub_mem h2 (hM_le hm)
    have hc0 : c = 0 := by simpa using (show c ∈ (⊥ : AddSubgroup _) from hC_inf ▸ ⟨hc2, hc⟩)
    simpa [hc0] using hm

/-- Every inflation homomorphism `𝒪^{gr}_{ℱ/H₂} →ₐ[ℚ] 𝒪^{gr}_{ℱ/H₁}` is injective. -/
theorem gradedBorelProductInflation_injective {r : ℕ} {H₁ H₂ : ConnectedTorusSubgroup r}
    (h : H₁.1 ≤ H₂.1) : Function.Injective (gradedBorelProductInflation h) := fun f g hfg ↦ by
  ext M; obtain ⟨K, hKM⟩ := exists_lift_sup_eq h M
  have hK := congrArg (gradedBorelEval K) hfg
  rw [gradedBorelProductInflation_eval, gradedBorelProductInflation_eval,
    gradedBorelEval_apply, gradedBorelEval_apply] at hK
  have hEq := borelInflation_injective (le_sup_left : K.1 ≤ K.1 ⊔ H₂.1) hK
  have hsub : liftComp h K = M := Subtype.ext hKM; cases hsub; exact hEq

/-- **Flatness of graded Borel inflation**: for every specialization `H₁ ≤ H₂` of connected
closed subgroups of `T^r`, `𝒪^{gr}_{ℱ/H₁}` is a flat `𝒪^{gr}_{ℱ/H₂}`-module via
`gradedBorelProductInflation h`. -/
theorem gradedBorelProduct_flat {r : ℕ} {H₁ H₂ : ConnectedTorusSubgroup r} (h : H₁.1 ≤ H₂.1) :
    let _ : Algebra (GradedBorelProduct H₂) (GradedBorelProduct H₁) :=
      (gradedBorelProductInflation h).toAlgebra
    Module.Flat (GradedBorelProduct H₂) (GradedBorelProduct H₁) := by
  let _ : Algebra (GradedBorelProduct H₂) (GradedBorelProduct H₁) :=
    (gradedBorelProductInflation h).toAlgebra
  refine Module.Flat.of_forall_isTrivialRelation fun {l} {f} {x} hrel ↦ ?_
  choose dVec hdVec using fun i : Fin l ↦ (x i).2
  let D := Finset.univ.sup dVec
  have hxD : ∀ (i : Fin l) K, (x i).1 K ∈ borelDegreeLe K.1 D :=
    fun i K ↦ borelDegreeLe_mono K.1 (Finset.le_sup (Finset.mem_univ i)) (hdVec i K)
  let m := l * (D + H₂.1.codim).choose H₂.1.codim
  let syzMap (L : { L : ClosedTorusSubgroup r // L.identityComponent = H₂.1 }) :
      (Fin l → borelDegreeLe L.1 D) →ₗ[ℚ] RationalBorelRing L.1 :=
    { toFun := fun g ↦ ∑ i : Fin l, (f i).1 L * (g i).1
      map_add' := fun _ _ ↦ by simp only [Pi.add_apply, Submodule.coe_add, mul_add,
        Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp only [Pi.smul_apply, SetLike.val_smul, mul_smul_comm,
        Finset.smul_sum, RingHom.id_apply] }
  let syz L := LinearMap.ker (syzMap L)
  have hspan_ex : ∀ L : { L : ClosedTorusSubgroup r // L.identityComponent = H₂.1 },
      ∃ v : Fin m → syz L, ∀ u : syz L, ∃ q : Fin m → ℚ, u = ∑ j : Fin m, q j • v j := fun L ↦ by
    have : Module.Free ℚ (syz L) := Module.Free.of_divisionRing ℚ (syz L)
    have : Module.Free ℚ (borelDegreeLe L.1 D) :=
      Module.Free.of_divisionRing ℚ (borelDegreeLe L.1 D)
    have hle : Module.finrank ℚ (syz L) ≤ m := by
      have hfin : Module.finrank ℚ (Fin l → borelDegreeLe L.1 D) = m := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, finrank_borelDegreeLe, ← L.1.codim_identityComponent, L.2]
      exact hfin ▸ Submodule.finrank_le (syz L)
    let b := Module.finBasis ℚ (syz L); let dL := Module.finrank ℚ (syz L)
    refine ⟨fun j ↦ if hj : j.1 < dL then b ⟨j.1, hj⟩ else 0,
      fun u ↦ ⟨fun j ↦ if hj : j.1 < dL then b.repr u ⟨j.1, hj⟩ else 0, ?_⟩⟩
    conv_lhs => rw [← b.sum_repr u]
    symm; calc _ = ∑ j ∈ Finset.univ.image (Fin.castLE hle),
          (if hj : j.1 < dL then b.repr u ⟨j.1, hj⟩ else 0) •
            (if hj : j.1 < dL then b ⟨j.1, hj⟩ else 0) :=
        (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
          have : ¬ j.1 < dL := fun hlt ↦
            hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          simp [this]).symm
      _ = ∑ k : Fin dL, b.repr u k • b k := by
          rw [Finset.sum_image (fun _ _ _ _ hab ↦ Fin.castLE_injective hle hab)]
          exact Finset.sum_congr rfl fun k _ ↦ by simp [dL, k.isLt]
  choose vVec hvSpan using hspan_ex
  let a : Fin l → Fin m → GradedBorelProduct H₂ := fun i j ↦
    ⟨fun L ↦ ((vVec L j).1 i).1, ⟨D, fun L ↦ ((vVec L j).1 i).2⟩⟩
  have hfa : ∀ j : Fin m, ∑ i : Fin l, f i * a i j = 0 := fun j ↦ by
    ext L; exact (show gradedBorelEval L (∑ i, f i * a i j) = ∑ i, (f i).1 L * (a i j).1 L by
      rw [map_sum]; simp).trans (vVec L j).2
  have hdec : ∀ K, ∃ yK : Fin m → RationalBorelRing K.1, (∀ j, yK j ∈ borelDegreeLe K.1 D) ∧
      (∀ i, (x i).1 K = ∑ j : Fin m, borelInflation (le_sup_left : K.1 ≤ (liftComp h K).1)
        ((a i j).1 (liftComp h K)) * yK j) := fun K ↦ by
    obtain ⟨Φ, hΦC, hΦdeg⟩ :=
      borelInflation_mvPolynomial_decomposition (le_sup_left : K.1 ≤ (liftComp h K).1)
    let c := K.1.codim - (liftComp h K).1.codim
    let S_D : Finset (Fin c →₀ ℕ) := Finset.univ.biUnion fun i : Fin l ↦ (Φ ((x i).1 K)).support
    have hSD_deg : ∀ α ∈ S_D, α.degree ≤ D := fun α hα ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hα; by_contra hgt; push Not at hgt
      exact MvPolynomial.mem_support_iff.mp hi (((hΦdeg D ((x i).1 K)).mp (hxD i K) α).2 hgt)
    have hcoeff_syz : ∀ α (hα : α ∈ S_D), (fun i : Fin l ↦ (⟨(Φ ((x i).1 K)).coeff α,
        borelDegreeLe_mono (liftComp h K).1 (Nat.sub_le D α.degree)
          (((hΦdeg D ((x i).1 K)).mp (hxD i K) α).1 (hSD_deg α hα))⟩ :
          borelDegreeLe (liftComp h K).1 D)) ∈ syz (liftComp h K) := fun α _ ↦ by
      change ∑ i : Fin l, (f i).1 (liftComp h K) * (Φ ((x i).1 K)).coeff α = 0
      have hrelK : ∑ i : Fin l, borelInflation (le_sup_left : K.1 ≤ (liftComp h K).1)
          ((f i).1 (liftComp h K)) * (x i).1 K = 0 := by
        have hK := congrArg (gradedBorelEval K) hrel; rw [map_sum, map_zero] at hK; rw [← hK]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Algebra.smul_def, map_mul]
        exact congrArg (· * (x i).1 K) (gradedBorelProductInflation_eval h (f i) K).symm
      have hΦ0 := congrArg (fun z ↦ (Φ z).coeff α) hrelK
      rw [map_zero, map_sum, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply] at hΦ0
      rw [← hΦ0]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hΦC,
        MvPolynomial.coeff_C_mul]
    choose qVec hqVec using fun α : S_D ↦ hvSpan (liftComp h K)
      ⟨fun i ↦ ⟨(Φ ((x i).1 K)).coeff α.1, borelDegreeLe_mono (liftComp h K).1
        (Nat.sub_le D α.1.degree) (((hΦdeg D ((x i).1 K)).mp (hxD i K) α.1).1
          (hSD_deg α.1 α.2))⟩, hcoeff_syz α.1 α.2⟩
    let yK : Fin m → RationalBorelRing K.1 := fun j ↦ Φ.symm (∑ α ∈ S_D.attach,
      MvPolynomial.monomial α.1 (algebraMap ℚ (RationalBorelRing (liftComp h K).1) (qVec α j)))
    have hcoeff_y : ∀ (j : Fin m) (β : Fin c →₀ ℕ), (Φ (yK j)).coeff β = if hβ : β ∈ S_D then
        algebraMap ℚ (RationalBorelRing (liftComp h K).1) (qVec ⟨β, hβ⟩ j) else 0 := fun j β ↦ by
      simp only [yK, AlgEquiv.apply_symm_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases hβ : β ∈ S_D
      · simp only [hβ, ↓reduceDIte]
        rw [Finset.sum_eq_single ⟨β, hβ⟩ (fun α _ hne ↦ by
          simp [show α.1 ≠ β from fun hEq ↦ hne (Subtype.ext hEq)])
          (fun hm ↦ absurd (Finset.mem_attach _ _) hm)]; simp
      · simp only [hβ, ↓reduceDIte]
        exact Finset.sum_eq_zero fun α _ ↦ by simp [show α.1 ≠ β from fun hEq ↦ hβ (hEq ▸ α.2)]
    refine ⟨yK, fun j ↦ (hΦdeg D (yK j)).mpr fun β ↦ ⟨fun _ ↦ ?_, fun hgt ↦ ?_⟩, fun i ↦ ?_⟩
    · rw [hcoeff_y]; by_cases hβ : β ∈ S_D
      · simp only [hβ, ↓reduceDIte]; exact algebraMap_mem_borelDegreeLe (liftComp h K).1 _ _
      · simp only [hβ, ↓reduceDIte]; exact zero_mem _
    · rw [hcoeff_y]; simp [show β ∉ S_D from fun hm ↦ not_le_of_gt hgt (hSD_deg β hm)]
    · apply Φ.injective; rw [map_sum]; ext β; rw [MvPolynomial.coeff_sum]
      simp_rw [map_mul, hΦC, MvPolynomial.coeff_C_mul, hcoeff_y _ β]
      by_cases hβ : β ∈ S_D
      · simp only [hβ, ↓reduceDIte]
        simpa [a, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_eq_mul, Finset.sum_apply]
          using congrArg (fun u : syz (liftComp h K) ↦ (u.1 i).1) (hqVec ⟨β, hβ⟩)
      · simp only [hβ, ↓reduceDIte, mul_zero, Finset.sum_const_zero]
        by_contra hne
        exact hβ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          MvPolynomial.mem_support_iff.mpr hne⟩)
  choose yVec hyDeg hyEq using hdec
  refine ⟨m, a, fun j ↦ ⟨fun K ↦ yVec K j, ⟨D, fun K ↦ hyDeg K j⟩⟩, fun i ↦ ?_, hfa⟩
  ext K
  have hsum : gradedBorelEval K (∑ j : Fin m, a i j •
      (⟨fun K ↦ yVec K j, ⟨D, fun K ↦ hyDeg K j⟩⟩ : GradedBorelProduct H₁)) = ∑ j : Fin m,
      borelInflation (le_sup_left : K.1 ≤
        (liftComp h K).1) ((a i j).1 (liftComp h K)) * yVec K j := by
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Algebra.smul_def, map_mul]
    exact congrArg (· * yVec K j) (gradedBorelProductInflation_eval h (a i j) K)
  exact (hyEq K i).trans hsum.symm

/-! ### 3. Relative Euler Submonoids and Localization Cocycle -/
section
variable {r : ℕ}
/-- Relative representation Euler class `e_χ ∈ 𝒪^{gr}_{ℱ/H}` for `χ ∈ H^⊥`, equal to
`borelEulerClass K.1 χ` at components `K` annihilated by `χ` and `1` elsewhere. -/
noncomputable def gradedRepEulerClass (H : ConnectedTorusSubgroup r) (χ : CharacterLattice r)
    (_ : χ ∈ characterAnnihilator r H.1.subgroup) : GradedBorelProduct H :=
  ⟨fun K ↦ by classical exact
      if hK : χ ∈ characterAnnihilator r K.1.subgroup then borelEulerClass K.1 χ hK else 1,
    ⟨1, fun K ↦ by classical by_cases hK : χ ∈ characterAnnihilator r K.1.subgroup <;>
      simp [hK, borelEulerClass_mem_borelDegreeLe, one_mem_borelDegreeLe]⟩⟩

theorem gradedRepEulerClass_eval_of_mem {H : ConnectedTorusSubgroup r} {χ : CharacterLattice r}
    (hχ : χ ∈ characterAnnihilator r H.1.subgroup) {K : ComponentTorusSubgroup H}
    (hK : χ ∈ characterAnnihilator r K.1.subgroup) :
    (gradedRepEulerClass H χ hχ).1 K = borelEulerClass K.1 χ hK := by
  classical simp only [gradedRepEulerClass, hK, ↓reduceDIte]

theorem gradedRepEulerClass_eval_of_notMem {H : ConnectedTorusSubgroup r} {χ : CharacterLattice r}
    (hχ : χ ∈ characterAnnihilator r H.1.subgroup) {K : ComponentTorusSubgroup H}
    (hK : χ ∉ characterAnnihilator r K.1.subgroup) :
    (gradedRepEulerClass H χ hχ).1 K = 1 := by
  classical simp only [gradedRepEulerClass, hK, ↓reduceDIte]

/-- Relative Euler multiplicative submonoid `ℰ_{H₂/H₁} ⊆ 𝒪^{gr}_{ℱ/H₁}` generated by the
representation Euler classes of characters `χ ∈ H₁^⊥` that are essential on `H₂`. -/
def gradedEulerSubmonoid {H₁ H₂ : ConnectedTorusSubgroup r} (_ : H₁.1 ≤ H₂.1) :
    Submonoid (GradedBorelProduct H₁) :=
  Submonoid.closure { f | ∃ (χ : CharacterLattice r)
    (hχ : χ ∈ characterAnnihilator r H₁.1.subgroup),
    IsEssentialCharacter H₂.1 χ ∧ f = gradedRepEulerClass H₁ χ hχ }

theorem gradedRepEulerClass_mem_gradedEulerSubmonoid {H₁ H₂ : ConnectedTorusSubgroup r}
    (h : H₁.1 ≤ H₂.1) {χ : CharacterLattice r} (hχ : χ ∈ characterAnnihilator r H₁.1.subgroup)
    (hess : IsEssentialCharacter H₂.1 χ) : gradedRepEulerClass H₁ χ hχ ∈ gradedEulerSubmonoid h :=
  Submonoid.subset_closure ⟨χ, hχ, hess, rfl⟩

/-- Induction principle for the relative Euler multiplicative submonoid `gradedEulerSubmonoid h`. -/
theorem gradedEulerSubmonoid_induction {H₁ H₂ : ConnectedTorusSubgroup r} (h : H₁.1 ≤ H₂.1)
    {p : (x : GradedBorelProduct H₁) → x ∈ gradedEulerSubmonoid h → Prop}
    (mem : ∀ (χ : CharacterLattice r) (hχ : χ ∈ characterAnnihilator r H₁.1.subgroup)
      (hess : IsEssentialCharacter H₂.1 χ),
      p (gradedRepEulerClass H₁ χ hχ) (gradedRepEulerClass_mem_gradedEulerSubmonoid h hχ hess))
    (one : p 1 (gradedEulerSubmonoid h).one_mem)
    (mul : ∀ x y hx hy, p x hx → p y hy → p (x * y) ((gradedEulerSubmonoid h).mul_mem hx hy))
    {s : GradedBorelProduct H₁} (hs : s ∈ gradedEulerSubmonoid h) : p s hs :=
  Submonoid.closure_induction
    (fun _ hf ↦ let ⟨χ, hχ, hess, hEq⟩ := hf; hEq ▸ mem χ hχ hess) one mul hs

/-- Every element of `ℰ_{H₂/H₁}` is nonzero in every component `R_K` (`K⁰ = H₁`). -/
theorem gradedEulerSubmonoid_eval_ne_zero {H₁ H₂ : ConnectedTorusSubgroup r} (h : H₁.1 ≤ H₂.1)
    {s : GradedBorelProduct H₁} (hs : s ∈ gradedEulerSubmonoid h)
    (K : { K : ClosedTorusSubgroup r // K.identityComponent = H₁.1 }) : s.1 K ≠ 0 := by
  have := (rationalBorelRing_quotientTorus_polyRing K.1).2.1
  induction hs using Submonoid.closure_induction with
  | mem _ hf =>
    obtain ⟨χ, hχ, hess, rfl⟩ := hf
    by_cases hK : χ ∈ characterAnnihilator r K.1.subgroup
    · rw [gradedRepEulerClass_eval_of_mem hχ hK]
      exact borelEulerClass_ne_zero K.1 hK (isEssentialCharacter_ne_zero hess)
    · rw [gradedRepEulerClass_eval_of_notMem hχ hK]; exact one_ne_zero
  | one => exact one_ne_zero
  | mul _ _ _ _ ha hb => exact mul_ne_zero ha hb

/-- Every element of `ℰ_{H₂/H₁}` is a non-zero-divisor in `𝒪^{gr}_{ℱ/H₁}`. -/
theorem gradedEulerSubmonoid_le_nonZeroDivisors {H₁ H₂ : ConnectedTorusSubgroup r} (h : H₁.1 ≤
    H₂.1) :
    gradedEulerSubmonoid h ≤ nonZeroDivisors (GradedBorelProduct H₁) :=
  fun s hs ↦ mem_nonZeroDivisors_iff.mpr ⟨fun _ hsg ↦ by
    ext K; have := (rationalBorelRing_quotientTorus_polyRing K.1).2.1
    exact (mul_eq_zero.mp (congrArg (gradedBorelEval K) hsg)).resolve_left
      (gradedEulerSubmonoid_eval_ne_zero h hs K), fun _ hgs ↦ by
    ext K; have := (rationalBorelRing_quotientTorus_polyRing K.1).2.1
    exact (mul_eq_zero.mp (congrArg (gradedBorelEval K) hgs)).resolve_right
      (gradedEulerSubmonoid_eval_ne_zero h hs K)⟩

theorem zero_notMem_gradedEulerSubmonoid {H₁ H₂ : ConnectedTorusSubgroup r} (h : H₁.1 ≤ H₂.1) :
    (0 : GradedBorelProduct H₁) ∉ gradedEulerSubmonoid h := fun h0 ↦
  gradedEulerSubmonoid_eval_ne_zero h h0
    ⟨H₁.1, (ClosedTorusSubgroup.isConnected_def H₁.1).mp H₁.2⟩ rfl

theorem gradedEulerLocalization_algebraMap_injective {H₁ H₂ : ConnectedTorusSubgroup r}
    (h : H₁.1 ≤ H₂.1) : Function.Injective
      (algebraMap (GradedBorelProduct H₁) (Localization (gradedEulerSubmonoid h))) :=
  IsLocalization.injective (Localization (gradedEulerSubmonoid h))
    (gradedEulerSubmonoid_le_nonZeroDivisors h)

@[simp] theorem gradedEulerSubmonoid_refl (H : ConnectedTorusSubgroup r) :
    gradedEulerSubmonoid (le_refl H.1) = ⊥ :=
  eq_bot_iff.mpr (Submonoid.closure_le.mpr fun _ ⟨χ, hχ, hess, _⟩ ↦
    absurd hχ ((isEssentialCharacter_def H.1 χ).mp hess))

/-- Inflation preserves relative representation Euler classes identically. -/
theorem gradedBorelProductInflation_gradedRepEulerClass {H₁ H₂ : ConnectedTorusSubgroup r}
    (h : H₁.1 ≤ H₂.1) (χ : CharacterLattice r) (hχ₂ : χ ∈ characterAnnihilator r H₂.1.subgroup) :
    gradedBorelProductInflation h (gradedRepEulerClass H₂ χ hχ₂) =
      gradedRepEulerClass H₁ χ (characterAnnihilator_anti h hχ₂) := by
  ext K; change gradedBorelEval K (gradedBorelProductInflation h _) = _
  rw [gradedBorelProductInflation_eval, gradedBorelEval_apply]
  have hiff : χ ∈ characterAnnihilator r (K.1 ⊔ H₂.1).subgroup ↔
      χ ∈ characterAnnihilator r K.1.subgroup := by
    rw [ClosedTorusSubgroup.characterAnnihilator_sup]; exact ⟨fun m ↦ m.1, fun m ↦ ⟨m, hχ₂⟩⟩
  by_cases hK : χ ∈ characterAnnihilator r K.1.subgroup
  · rw [gradedRepEulerClass_eval_of_mem hχ₂ (hiff.mpr hK), borelInflation_eulerClass,
      gradedRepEulerClass_eval_of_mem _ hK]
  · rw [gradedRepEulerClass_eval_of_notMem hχ₂ (mt hiff.mp hK), map_one,
      gradedRepEulerClass_eval_of_notMem _ hK]

theorem gradedEulerSubmonoid_mono {H₁ H₂ H₃ : ConnectedTorusSubgroup r}
    (h₁₂ : H₁.1 ≤ H₂.1) (h₂₃ : H₂.1 ≤ H₃.1) :
    gradedEulerSubmonoid h₁₂ ≤ gradedEulerSubmonoid (le_trans h₁₂ h₂₃) :=
  Submonoid.closure_le.mpr fun _ ⟨_, hχ, hess, hf⟩ ↦
    hf ▸ gradedRepEulerClass_mem_gradedEulerSubmonoid _ hχ (isEssentialCharacter_mono h₂₃ hess)

theorem gradedBorelProductInflation_maps_gradedEulerSubmonoid {H₁ H₂ H₃ : ConnectedTorusSubgroup r}
    (h₁₂ : H₁.1 ≤ H₂.1) (h₂₃ : H₂.1 ≤ H₃.1) {s : GradedBorelProduct H₂}
    (hs : s ∈ gradedEulerSubmonoid h₂₃) :
    gradedBorelProductInflation h₁₂ s ∈ gradedEulerSubmonoid (le_trans h₁₂ h₂₃) := by
  induction hs using Submonoid.closure_induction with
  | mem _ hf =>
    obtain ⟨χ, hχ, hess, rfl⟩ := hf; rw [gradedBorelProductInflation_gradedRepEulerClass]
    exact gradedRepEulerClass_mem_gradedEulerSubmonoid _ _ hess
  | one => rw [map_one]; exact one_mem _
  | mul _ _ _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

/-- **Multiplicative-set factorization**: for every chain `H₁ ≤ H₂ ≤ H₃`, each element of
`ℰ_{H₃/H₁}` factors as `s₁ * infl(s₂)` with `s₁ ∈ ℰ_{H₂/H₁}` and `s₂ ∈ ℰ_{H₃/H₂}`. -/
theorem gradedEulerSubmonoid_factor {H₁ H₂ H₃ : ConnectedTorusSubgroup r}
    (h₁₂ : H₁.1 ≤ H₂.1) (h₂₃ : H₂.1 ≤ H₃.1) {s : GradedBorelProduct H₁}
    (hs : s ∈ gradedEulerSubmonoid (le_trans h₁₂ h₂₃)) :
    ∃ s₁ ∈ gradedEulerSubmonoid h₁₂, ∃ s₂ ∈ gradedEulerSubmonoid h₂₃,
      s = s₁ * gradedBorelProductInflation h₁₂ s₂ := by
  induction hs using Submonoid.closure_induction with
  | mem _ hf =>
    obtain ⟨χ, hχ₁, hess₃, rfl⟩ := hf
    by_cases hχ₂ : χ ∈ characterAnnihilator r H₂.1.subgroup
    · exact ⟨1, one_mem _, gradedRepEulerClass H₂ χ hχ₂,
        gradedRepEulerClass_mem_gradedEulerSubmonoid h₂₃ hχ₂ hess₃,
        by rw [one_mul, gradedBorelProductInflation_gradedRepEulerClass]⟩
    · exact ⟨gradedRepEulerClass H₁ χ hχ₁, gradedRepEulerClass_mem_gradedEulerSubmonoid h₁₂ hχ₁
        ((isEssentialCharacter_def H₂.1 χ).mpr hχ₂), 1, one_mem _, by rw [map_one, mul_one]⟩
  | one => exact ⟨1, one_mem _, 1, one_mem _, by simp⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := ha; obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := hb
    exact ⟨a₁ * b₁, mul_mem ha₁ hb₁, a₂ * b₂, mul_mem ha₂ hb₂, by rw [map_mul]; ring⟩

end

private noncomputable def localizationTensorEquiv {R₂ R₁ : Type*} [CommRing R₂] [CommRing R₁]
    [Algebra R₂ R₁] (S₁₂ S₁₃ : Submonoid R₁) (S₂₃ : Submonoid R₂)
    (hmono : S₁₂ ≤ S₁₃) (hmap : ∀ s ∈ S₂₃, algebraMap R₂ R₁ s ∈ S₁₃)
    (hfac : ∀ s ∈ S₁₃, ∃ s₁ ∈ S₁₂, ∃ s₂ ∈ S₂₃, s = s₁ * algebraMap R₂ R₁ s₂) :
    (Localization S₁₂ ⊗[R₂] Localization S₂₃) ≃ₐ[R₁] Localization S₁₃ := by
  let f : Localization S₁₂ →ₐ[R₁] Localization S₁₃ := IsLocalization.liftAlgHom (M := S₁₂)
    (f := Algebra.ofId R₁ _) fun y ↦ IsLocalization.map_units _ ⟨y.1, hmono y.2⟩
  let g : Localization S₂₃ →ₐ[R₂] Localization S₁₃ := IsLocalization.liftAlgHom (M := S₂₃)
    (f := Algebra.ofId R₂ _) fun y ↦ by
      rw [Algebra.ofId_apply, IsScalarTower.algebraMap_apply R₂ R₁ (Localization S₁₃)]
      exact IsLocalization.map_units _ ⟨algebraMap R₂ R₁ y.1, hmap y.1 y.2⟩
  let bwd : Localization S₁₃ →ₐ[R₁] (Localization S₁₂ ⊗[R₂] Localization S₂₃) :=
    IsLocalization.liftAlgHom (M := S₁₃) (f := Algebra.ofId R₁ _) fun s ↦ by
      obtain ⟨s₁, hs₁, s₂, hs₂, hEq⟩ := hfac s.1 s.2
      have h1 := (IsLocalization.map_units (Localization S₁₂) ⟨s₁, hs₁⟩).map
        (Algebra.TensorProduct.includeLeft :
          Localization S₁₂ →ₐ[R₁] Localization S₁₂ ⊗[R₂] Localization S₂₃)
      have h2 := (IsLocalization.map_units (Localization S₂₃) ⟨s₂, hs₂⟩).map
        (Algebra.TensorProduct.includeRight :
          Localization S₂₃ →ₐ[R₂] Localization S₁₂ ⊗[R₂] Localization S₂₃)
      have hprod : algebraMap R₁ (Localization S₁₂ ⊗[R₂] Localization S₂₃) s.1 =
          ((algebraMap R₁ (Localization S₁₂) s₁) ⊗ₜ[R₂] (1 : Localization S₂₃)) *
          ((1 : Localization S₁₂) ⊗ₜ[R₂] (algebraMap R₂ (Localization S₂₃) s₂)) := by
        rw [hEq, map_mul]
        change (algebraMap R₁ (Localization S₁₂) s₁ ⊗ₜ[R₂] (1 : Localization S₂₃)) *
          (algebraMap R₁ (Localization S₁₂) (algebraMap R₂ R₁ s₂) ⊗ₜ[R₂] _) = _
        congr 1; rw [← IsScalarTower.algebraMap_apply R₂ R₁ (Localization S₁₂),
          Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
      rw [Algebra.ofId_apply]; exact hprod ▸ h1.mul h2
  exact AlgEquiv.ofAlgHom (Algebra.TensorProduct.lift f g fun _ _ ↦ Commute.all _ _) bwd
    (IsLocalization.algHom_ext S₁₃ (by ext)) (Algebra.TensorProduct.ext
      (IsLocalization.algHom_ext S₁₂ (by ext)) (IsLocalization.algHom_ext S₂₃ (by ext)))

/-- **Localization tensor-product cocycle**: for every chain `H₁ ≤ H₂ ≤ H₃` of connected
closed subgroups of `T^r`,
`ℰ_{H₂/H₁}⁻¹ 𝒪^{gr}_{ℱ/H₁} ⊗_{𝒪^{gr}_{ℱ/H₂}} ℰ_{H₃/H₂}⁻¹ 𝒪^{gr}_{ℱ/H₂}
  ≃ₐ[𝒪^{gr}_{ℱ/H₁}] ℰ_{H₃/H₁}⁻¹ 𝒪^{gr}_{ℱ/H₁}`. -/
noncomputable def gradedEulerLocalizationCocycleEquiv {r : ℕ}
    {H₁ H₂ H₃ : ConnectedTorusSubgroup r} (h₁₂ : H₁.1 ≤ H₂.1) (h₂₃ : H₂.1 ≤ H₃.1) :
    let _ : Algebra (GradedBorelProduct H₂) (GradedBorelProduct H₁) :=
      (gradedBorelProductInflation h₁₂).toAlgebra
    (Localization (gradedEulerSubmonoid h₁₂) ⊗[GradedBorelProduct H₂]
        Localization (gradedEulerSubmonoid h₂₃)) ≃ₐ[GradedBorelProduct H₁]
      Localization (gradedEulerSubmonoid (le_trans h₁₂ h₂₃)) :=
  let _ : Algebra (GradedBorelProduct H₂) (GradedBorelProduct H₁) :=
    (gradedBorelProductInflation h₁₂).toAlgebra
  localizationTensorEquiv (gradedEulerSubmonoid h₁₂) (gradedEulerSubmonoid (le_trans h₁₂ h₂₃))
    (gradedEulerSubmonoid h₂₃) (gradedEulerSubmonoid_mono h₁₂ h₂₃)
    (fun _ hs ↦ gradedBorelProductInflation_maps_gradedEulerSubmonoid h₁₂ h₂₃ hs)
    (fun _ hs ↦ gradedEulerSubmonoid_factor h₁₂ h₂₃ hs)

/-- Every relative Euler localization `ℰ_{H₂/H₁}⁻¹ 𝒪^{gr}_{ℱ/H₁}` is flat over `𝒪^{gr}_{ℱ/H₂}`. -/
theorem gradedEulerLocalization_flat {r : ℕ} {H₁ H₂ : ConnectedTorusSubgroup r} (h : H₁.1 ≤ H₂.1) :
    let _ : Algebra (GradedBorelProduct H₂) (GradedBorelProduct H₁) :=
      (gradedBorelProductInflation h).toAlgebra
    Module.Flat (GradedBorelProduct H₂) (Localization (gradedEulerSubmonoid h)) := by
  let _ : Algebra (GradedBorelProduct H₂) (GradedBorelProduct H₁) :=
    (gradedBorelProductInflation h).toAlgebra
  have : Module.Flat (GradedBorelProduct H₂) (GradedBorelProduct H₁) := gradedBorelProduct_flat h
  exact Localization.flat (GradedBorelProduct H₁) (gradedEulerSubmonoid h)

end

end PaperLib.AlgebraicTopology.GreenleesRationalTorus
