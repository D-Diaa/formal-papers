module

public import PaperLib.RepresentationTheory.SymmetricAlgebra.PrimaryInvariants

import PaperLib.RingTheory.CohenMacaulay.MiracleFlatness.Hironaka
import Mathlib.RingTheory.Smooth.Quotient
import TauCeti.LinearAlgebra.SymmetricAlgebra.Regular
import TauCeti.RingTheory.GradedAlgebra.HilbertSeries
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Hironaka Decompositions, Homogeneous Secondary Bases, and Weighted Hilbert Series

Given a primary invariant system `(P, d)` for a finite-dimensional representation
`ρ : Representation K G M` over a field `K`, the polynomial subalgebra
`Algebra.adjoin K (Set.range P)` is a regular integral domain over which `SymmetricAlgebra K M` is
module-finite and torsion-free. This module establishes Hironaka miracle projectivity and flatness
of `SymmetricAlgebra K M` over `Algebra.adjoin K (Set.range P)`, proves that whenever `#G` is
invertible in `K` every character-twisted semi-invariant submodule `hP.semiInvariantsSubmodule χ`
(and at `χ = 1` the invariant submodule `hP.invariantsSubmodule`) admits a finite homogeneous
`Algebra.adjoin K (Set.range P)`-basis of secondary invariants and is therefore free, and derives
unique polynomial expansions together with the rational weighted Hilbert-series identity under
standard Lean axioms.

## Main declarations

- `Representation.IsPrimaryInvariantSystem.projective_symmetricAlgebra`,
  `Representation.IsPrimaryInvariantSystem.flat_symmetricAlgebra`: Hironaka miracle projectivity
  and flatness of `SymmetricAlgebra K M` over `Algebra.adjoin K (Set.range P)`.
- `Representation.IsPrimaryInvariantSystem.exists_homogeneous_basis_semiInvariants`,
  `Representation.IsPrimaryInvariantSystem.free_symmetricAlgebraSemiInvariants`,
  `Representation.IsPrimaryInvariantSystem.exists_homogeneous_basis_invariants`,
  `Representation.IsPrimaryInvariantSystem.free_symmetricAlgebraInvariants`: existence of finite
  homogeneous secondary bases and freeness over `Algebra.adjoin K (Set.range P)` when `#G` is
  invertible in `K`.
- `Representation.IsPrimaryInvariantSystem.existsUnique_aeval_mul_semiInvariants`,
  `Representation.IsPrimaryInvariantSystem.existsUnique_aeval_mul_invariants`: unique polynomial
  expansion along any finite secondary basis over `Algebra.adjoin R (Set.range P)`.
- `Representation.IsPrimaryInvariantSystem.mk_finrank_semiInvariants_mul_prod_one_sub_X_pow`,
  `Representation.IsPrimaryInvariantSystem.mk_finrank_invariants_mul_prod_one_sub_X_pow`: formal
  Hilbert-series identities multiplying `H(Sym_K(M)^χ, X)` and `H(Sym_K(M)^G, X)` by
  `∏ i, (1 - X ^ d i)` to yield `∑ j, X ^ e j`.
-/

public section

open SymmetricAlgebra TauCeti.SymmetricAlgebra

namespace Representation

/-! ### 1. Hironaka Free-Module Decomposition and Homogeneous Secondary Bases -/

section HironakaDecomposition

private lemma linearIndependent_of_flat_of_ker_le {R N : Type*} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [AddCommGroup N] [Module R N] (m₀ : Ideal R) (hm₀ : m₀ ≠ ⊤)
    [Module.Flat R N] {m : ℕ} (S₀ : Fin m → N) (hspan : Submodule.span R (Set.range S₀) = ⊤)
    (hker_mem : ∀ c : Fin m →₀ R, Finsupp.linearCombination R S₀ c = 0 → ∀ j, c j ∈ m₀) :
    LinearIndependent R S₀ := by
  have : IsNoetherian R (Fin m →₀ R) := isNoetherian_of_isNoetherianRing_of_finite R (Fin m →₀ R)
  let ψ : (Fin m →₀ R) →ₗ[R] N := Finsupp.linearCombination R S₀
  have hψ_surj : Function.Surjective ψ := by
    rwa [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
  have hker_le : LinearMap.ker ψ ≤ m₀ • ⊤ := fun x hx ↦ by
    have hx_single : x = ∑ j : Fin m, x j • Finsupp.single j 1 := by simp [Finsupp.univ_sum_single]
    rw [hx_single]; exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem_smul (hker_mem x (LinearMap.mem_ker.mp hx) j) Submodule.mem_top
  have hker_smul : LinearMap.ker ψ ≤ m₀ • LinearMap.ker ψ :=
    (le_inf le_rfl hker_le).trans_eq <|
      LinearMap.ker_inf_smul_top_eq_smul_of_flat (R := R) (M := Fin m →₀ R) (N := N) m₀ ψ hψ_surj
  obtain ⟨r, hr_mem, hr_kill⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (M := Fin m →₀ R) m₀ (LinearMap.ker ψ) (IsNoetherian.noetherian _) hker_smul
  have hr_ne : r ≠ 0 := fun hr0 ↦
    hm₀ ((Ideal.eq_top_iff_one m₀).mpr (by simpa [hr0] using m₀.neg_mem hr_mem))
  rw [linearIndependent_iff_ker, eq_bot_iff]
  exact fun x hx ↦ (smul_eq_zero.mp (hr_kill x hx)).resolve_left hr_ne

namespace IsPrimaryInvariantSystem

section TwistedReynoldsRetract

variable {R G M ι : Type*} [CommRing R] [Group G] [Fintype G] [Invertible (Fintype.card G : R)]
  [AddCommMonoid M] [Module R M] {ρ : Representation R G M}
  {P : ι → SymmetricAlgebra R M} {d : ι → ℕ}

private noncomputable def twistedReynolds (hP : ρ.IsPrimaryInvariantSystem P d) (χ : G →* Rˣ) :
    SymmetricAlgebra R M →ₗ[Algebra.adjoin R (Set.range P)] hP.semiInvariantsSubmodule χ where
  toFun p := ⟨(ρ.symmetricAlgebraTwistedReynolds χ p : SymmetricAlgebra R M),
    (hP.mem_semiInvariantsSubmodule χ _).mpr <|
      (ρ.mem_symmetricAlgebraSemiInvariants χ _).mpr
        ((ρ.mem_symmetricAlgebraSemiInvariantsOver χ _).mp
          (ρ.symmetricAlgebraTwistedReynolds χ p).2)⟩
  map_add' p q := Subtype.ext <| by
    rw [Submodule.coe_add]
    change ((ρ.symmetricAlgebraTwistedReynolds χ (p + q) : _) : SymmetricAlgebra R M) = _
    rw [map_add, Submodule.coe_add]
  map_smul' a p := Subtype.ext <| by
    let a' : ρ.symmetricAlgebraInvariants := ⟨a.1, hP.adjoin_le_invariants a.2⟩
    have hsmul : a • p = a' • p := rfl
    rw [RingHom.id_apply, hP.coe_smul_semiInvariantsSubmodule]
    change ((ρ.symmetricAlgebraTwistedReynolds χ (a • p) : _) : SymmetricAlgebra R M) = _
    rw [hsmul, map_smul, SetLike.val_smul, Subalgebra.smul_def, smul_eq_mul]

private theorem twistedReynolds_coe (hP : ρ.IsPrimaryInvariantSystem P d) (χ : G →* Rˣ)
    (x : hP.semiInvariantsSubmodule χ) : hP.twistedReynolds χ x = x :=
  Subtype.ext <| ρ.coe_symmetricAlgebraTwistedReynolds_eq_self_of_mem
    ((hP.mem_semiInvariantsSubmodule χ x.1).mp x.2)

private theorem finite_semiInvariants (hP : ρ.IsPrimaryInvariantSystem P d) (χ : G →* Rˣ) :
    Module.Finite (Algebra.adjoin R (Set.range P)) (hP.semiInvariantsSubmodule χ) := by
  have := hP.finite
  exact Module.Finite.of_surjective (hP.twistedReynolds χ) fun x ↦ ⟨x, hP.twistedReynolds_coe χ x⟩

end TwistedReynoldsRetract

section MiracleFlatness

variable {K G M ι : Type*} [Field K] [Monoid G] [AddCommGroup M] [Module K M]
  [FiniteDimensional K M] {ρ : Representation K G M} {P : ι → SymmetricAlgebra K M} {d : ι → ℕ}

private theorem isRegularRing_adjoin (hP : ρ.IsPrimaryInvariantSystem P d) :
    IsRegularRing (Algebra.adjoin K (Set.range P)) := by
  have := hP.finite_index; exact IsRegularRing.of_ringEquiv hP.adjoinEquiv.toRingEquiv

/-- **Hironaka miracle projectivity:** `SymmetricAlgebra K M` is projective over
`Algebra.adjoin K (Set.range P)` for any primary invariant system `(P, d)`. -/
theorem projective_symmetricAlgebra (hP : ρ.IsPrimaryInvariantSystem P d) :
    Module.Projective (Algebra.adjoin K (Set.range P)) (SymmetricAlgebra K M) := by
  set R₀ := Algebra.adjoin K (Set.range P); have := hP.isRegularRing_adjoin; have := hP.finite
  have : FaithfulSMul R₀ (SymmetricAlgebra K M) :=
    (faithfulSMul_iff_algebraMap_injective R₀ (SymmetricAlgebra K M)).mpr Subtype.val_injective
  have : Module.IsTorsionFree R₀ (SymmetricAlgebra K M) := inferInstance
  exact (IsRegularRing.isCohenMacaulay_iff_projective_of_isTorsionFree
    (A := R₀) (B := SymmetricAlgebra K M)).mp inferInstance

/-- **Hironaka miracle flatness:** `SymmetricAlgebra K M` is flat over
`Algebra.adjoin K (Set.range P)` for any primary invariant system `(P, d)`. -/
theorem flat_symmetricAlgebra (hP : ρ.IsPrimaryInvariantSystem P d) :
    Module.Flat (Algebra.adjoin K (Set.range P)) (SymmetricAlgebra K M) := by
  have := hP.projective_symmetricAlgebra; infer_instance

end MiracleFlatness

section HomogeneousBasis

private noncomputable def liftSemi {R G M ι : Type*} [CommRing R] [Monoid G] [AddCommMonoid M]
    [Module R M] {ρ : Representation R G M} {P : ι → SymmetricAlgebra R M} {d : ι → ℕ}
    (hP : ρ.IsPrimaryInvariantSystem P d) (χ : G →* Rˣ)
    (y : ρ.symmetricAlgebraSemiInvariants χ) : hP.semiInvariantsSubmodule χ :=
  ⟨y.1, (hP.mem_semiInvariantsSubmodule χ _).mpr y.2⟩

private lemma decompose_mem_adjoin {R G M ι : Type*} [CommRing R] [Monoid G] [AddCommMonoid M]
    [Module R M] {ρ : Representation R G M} {P : ι → SymmetricAlgebra R M} {d : ι → ℕ}
    (hP : ρ.IsPrimaryInvariantSystem P d) {a : SymmetricAlgebra R M}
    (ha : a ∈ Algebra.adjoin R (Set.range P)) (k : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule R M) a k : SymmetricAlgebra R M) ∈
      Algebra.adjoin R (Set.range P) := by
  rw [Algebra.adjoin_range_eq_range_aeval] at ha ⊢; obtain ⟨q, rfl⟩ := ha
  exact ⟨MvPolynomial.weightedHomogeneousComponent d k q,
    TauCeti.GradedAlgebra.aeval_weightedHomogeneousComponent
      (homogeneousSubmodule R M) hP.mem_homogeneous q k⟩

private theorem span_semiInvariants_eq_top_of_quotient {K G M ι : Type*} [Field K] [Group G]
    [AddCommGroup M] [Module K M] {ρ : Representation K G M} {P : ι → SymmetricAlgebra K M}
    {d : ι → ℕ} (hP : ρ.IsPrimaryInvariantSystem P d) (χ : G →* Kˣ) {m : ℕ} {e : Fin m → ℕ}
    (S₀_K : Fin m → ρ.symmetricAlgebraSemiInvariants χ)
    (hS₀_hom : ∀ j, (S₀_K j : SymmetricAlgebra K M) ∈ homogeneousSubmodule K M (e j))
    (hquot : ∀ y : ρ.symmetricAlgebraSemiInvariants χ, ∃ c : Fin m → K,
      y - ∑ j : Fin m, c j • S₀_K j ∈ Submodule.span K
        {x : ρ.symmetricAlgebraSemiInvariants χ | ∃ r ∈
          (HomogeneousIdeal.irrelevant (homogeneousSubmodule K M)).toIdeal.under
            (Algebra.adjoin K (Set.range P)),
          ∃ z : ρ.symmetricAlgebraSemiInvariants χ, x.1 = r.1 * z.1}) :
    Submodule.span (Algebra.adjoin K (Set.range P)) (Set.range (hP.liftSemi χ ∘ S₀_K)) = ⊤ := by
  classical
  set R₀ := Algebra.adjoin K (Set.range P); set N := hP.semiInvariantsSubmodule χ
  let N₀ := ρ.symmetricAlgebraSemiInvariants χ; let Hsub := homogeneousSubmodule K M
  let m₀ : Ideal R₀ := (HomogeneousIdeal.irrelevant Hsub).toIdeal.under R₀
  let J₀ : Submodule K N₀ := Submodule.span K {x : N₀ | ∃ r ∈ m₀, ∃ z : N₀, x.1 = r.1 * z.1}
  let S₀ : Fin m → N := hP.liftSemi χ ∘ S₀_K
  let U : Submodule R₀ N := Submodule.span R₀ (Set.range S₀); let projN (n : ℕ) : N₀ →ₗ[K] N :=
    { toFun := fun y ↦ ⟨(DirectSum.decompose Hsub y.1 n : SymmetricAlgebra K M),
        (hP.mem_semiInvariantsSubmodule χ _).mpr
          ((ρ.decompose_mem_symmetricAlgebraSemiInvariants_iff χ y.1).mp y.2 n)⟩
      map_add' := fun x y ↦ Subtype.ext <| by
        change (DirectSum.decompose Hsub (x.1 + y.1) n : SymmetricAlgebra K M) = _
        rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]; rfl
      map_smul' := fun c x ↦ Subtype.ext <| by
        change (DirectSum.decompose Hsub (c • x.1) n : SymmetricAlgebra K M) = _
        rw [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul,
          RingHom.id_apply, SetLike.val_smul_of_tower] }
  have hpiece : ∀ n : ℕ, ∀ y : N₀, y.1 ∈ Hsub n → projN n y ∈ U := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hJ₀_proj : ∀ w ∈ J₀, projN n w ∈ U := fun w hw ↦ Submodule.span_induction
        (fun w₀ ⟨a, ha, z, hw₀⟩ ↦ by
          have ha0 : (DirectSum.decompose Hsub a.1 0 : SymmetricAlgebra K M) = 0 := by
            have ha_irrel : a.1 ∈ HomogeneousIdeal.irrelevant Hsub := ha
            rwa [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply] at ha_irrel
          let term (k : ℕ) : N := if k ≤ n then
            (⟨(DirectSum.decompose Hsub a.1 k : SymmetricAlgebra K M),
              decompose_mem_adjoin hP a.2 k⟩ : R₀) • projN (n - k) z else 0
          have heqN : projN n w₀ = ∑ k ∈ (DirectSum.decompose Hsub a.1).support, term k := by
            apply Subtype.ext; change (DirectSum.decompose Hsub w₀.1 n : SymmetricAlgebra K M) = _
            conv_lhs =>
              rw [hw₀, mul_comm, ← DirectSum.sum_support_decompose Hsub a.1, Finset.mul_sum,
                ← GradedRing.proj_apply, map_sum]
            rw [Submodule.coe_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [GradedRing.proj_apply,
              DirectSum.coe_decompose_mul_of_right_mem Hsub n (SetLike.coe_mem _)]
            dsimp only [term]; split_ifs
            · rw [hP.coe_smul_semiInvariantsSubmodule]; exact mul_comm _ _
            · rw [Submodule.coe_zero]
          rw [heqN]; refine U.sum_mem fun k hk ↦ ?_
          have hk_ne : k ≠ 0 := fun hrfl ↦ DFinsupp.mem_support_iff.mp hk (Subtype.ext (hrfl ▸ ha0))
          dsimp only [term]; split_ifs
          · let zk : N₀ := ⟨(DirectSum.decompose Hsub z.1 (n - k) : SymmetricAlgebra K M),
              (ρ.decompose_mem_symmetricAlgebraSemiInvariants_iff χ z.1).mp z.2 (n - k)⟩
            have hproj_zk : projN (n - k) zk = projN (n - k) z :=
              Subtype.ext (DirectSum.decompose_of_mem_same Hsub (SetLike.coe_mem _))
            have hmem := ih (n - k)
              (Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) (Nat.pos_of_ne_zero hk_ne))
              zk (SetLike.coe_mem _)
            rw [hproj_zk] at hmem; exact U.smul_mem _ hmem
          · exact U.zero_mem)
        (by rw [map_zero]; exact U.zero_mem)
        (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact U.add_mem ha hb)
        (fun c w₀ _ hw₀ ↦ by
          have hsmul : projN n (c • w₀) = algebraMap K R₀ c • projN n w₀ := Subtype.ext <| by
            rw [LinearMap.map_smul, SetLike.val_smul_of_tower, hP.coe_smul_semiInvariantsSubmodule]
            exact Algebra.smul_def c _
          rw [hsmul]; exact U.smul_mem _ hw₀) hw
      intro y _; obtain ⟨c, hc⟩ := hquot y; have hw_mem := hJ₀_proj _ hc
      have hsum_mem : projN n (∑ j : Fin m, c j • S₀_K j) ∈ U := by
        rw [map_sum]; refine U.sum_mem fun j _ ↦ ?_; rw [LinearMap.map_smul]
        have hsmul_R₀ : c j • projN n (S₀_K j) = algebraMap K R₀ (c j) • projN n (S₀_K j) :=
          Subtype.ext <| by
            rw [SetLike.val_smul_of_tower, hP.coe_smul_semiInvariantsSubmodule]
            exact Algebra.smul_def (c j) _
        rw [hsmul_R₀]; by_cases hej : e j = n
        · subst hej
          have hsame : projN (e j) (S₀_K j) = S₀ j :=
            Subtype.ext (DirectSum.decompose_of_mem_same Hsub (hS₀_hom j))
          rw [hsame]; exact U.smul_mem _ (Submodule.subset_span ⟨j, rfl⟩)
        · have hne : projN n (S₀_K j) = 0 :=
            Subtype.ext <| by
              change (DirectSum.decompose Hsub (S₀_K j).1 n : SymmetricAlgebra K M) = 0
              exact DirectSum.decompose_of_mem_ne Hsub (hS₀_hom j) hej
          rw [hne, smul_zero]; exact U.zero_mem
      have hadd := U.add_mem hw_mem hsum_mem; rwa [← map_add, sub_add_cancel] at hadd
  refine eq_top_iff.mpr fun y _ ↦ ?_
  have hy₀ : y.1 ∈ N₀ := (hP.mem_semiInvariantsSubmodule χ y.1).mp y.2
  have hsum_y : y = ∑ k ∈ (DirectSum.decompose Hsub y.1).support,
      projN k ⟨(DirectSum.decompose Hsub y.1 k : SymmetricAlgebra K M),
        (ρ.decompose_mem_symmetricAlgebraSemiInvariants_iff χ y.1).mp hy₀ k⟩ := by
    apply Subtype.ext; rw [Submodule.coe_sum]
    conv_lhs => rw [← DirectSum.sum_support_decompose Hsub y.1]
    exact Finset.sum_congr rfl fun k _ ↦
      (DirectSum.decompose_of_mem_same Hsub (SetLike.coe_mem _)).symm
  rw [hsum_y]; exact U.sum_mem fun k _ ↦ hpiece k _ (SetLike.coe_mem _)

variable {K G M ι : Type*} [Field K] [Group G] [Fintype G] [Invertible (Fintype.card G : K)]
  [AddCommGroup M] [Module K M] [FiniteDimensional K M] {ρ : Representation K G M}
  {P : ι → SymmetricAlgebra K M} {d : ι → ℕ}

private theorem flat_semiInvariants (hP : ρ.IsPrimaryInvariantSystem P d) (χ : G →* Kˣ) :
    Module.Flat (Algebra.adjoin K (Set.range P)) (hP.semiInvariantsSubmodule χ) := by
  have := hP.projective_symmetricAlgebra
  have : Module.Projective (Algebra.adjoin K (Set.range P)) (hP.semiInvariantsSubmodule χ) :=
    Module.Projective.of_split (hP.semiInvariantsSubmodule χ).subtype
      (hP.twistedReynolds χ) (LinearMap.ext <| hP.twistedReynolds_coe χ)
  infer_instance

private theorem linearIndependent_semiInvariants_of_quotient (hP : ρ.IsPrimaryInvariantSystem P d)
    (χ : G →* Kˣ) {m : ℕ} (S₀_K : Fin m → ρ.symmetricAlgebraSemiInvariants χ)
    (hspan_R₀ : Submodule.span (Algebra.adjoin K (Set.range P))
      (Set.range (hP.liftSemi χ ∘ S₀_K)) = ⊤)
    (J₀ : Submodule K (ρ.symmetricAlgebraSemiInvariants χ))
    (hπQ_mul : ∀ (r : Algebra.adjoin K (Set.range P)) (x : ρ.symmetricAlgebraSemiInvariants χ),
      J₀.mkQ ⟨r.1 * x.1,
        ρ.mul_mem_symmetricAlgebraSemiInvariants_of_mem_invariants
          (hP.adjoin_le_invariants r.2) x.2⟩ =
        SymmetricAlgebra.algebraMapInv r.1 • J₀.mkQ x)
    (hli_Q : LinearIndependent K (J₀.mkQ ∘ S₀_K)) :
    LinearIndependent (Algebra.adjoin K (Set.range P)) (hP.liftSemi χ ∘ S₀_K) := by
  classical
  let Hsub := homogeneousSubmodule K M; let S₀ := hP.liftSemi χ ∘ S₀_K
  let m₀ : Ideal (Algebra.adjoin K (Set.range P)) :=
    (HomogeneousIdeal.irrelevant Hsub).toIdeal.under (Algebra.adjoin K (Set.range P))
  have := hP.finite_index; have := hP.flat_semiInvariants χ
  have : IsNoetherianRing (Algebra.adjoin K (Set.range P)) :=
    isNoetherianRing_of_ringEquiv (MvPolynomial ι K) hP.adjoinEquiv.toRingEquiv
  have hm₀_ne_top : m₀ ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : SymmetricAlgebra K M) ∈ (HomogeneousIdeal.irrelevant Hsub).toIdeal :=
      (htop ▸ Submodule.mem_top : (1 : Algebra.adjoin K (Set.range P)) ∈ m₀)
    rw [toIdeal_irrelevant_eq_ker_algebraMapInv, RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  refine linearIndependent_of_flat_of_ker_le m₀ hm₀_ne_top S₀ hspan_R₀ fun x hx j ↦ ?_
  have hx_val : ∑ i : Fin m, (x i).1 * (S₀_K i).1 = 0 := by
    have hx_sum : ∑ i : Fin m, x i • S₀ i = 0 := by
      rw [← Finsupp.sum_fintype x (fun i a ↦ a • S₀ i) (fun _ ↦ zero_smul _ _)]; exact hx
    have hsub := congrArg (hP.semiInvariantsSubmodule χ).subtype hx_sum
    rw [map_zero, map_sum] at hsub
    exact (Finset.sum_congr rfl fun i _ ↦
      (hP.coe_smul_semiInvariantsSubmodule χ (x i) (S₀ i)).symm).trans hsub
  have hπ_sum : ∑ i : Fin m, SymmetricAlgebra.algebraMapInv (x i).1 • (J₀.mkQ ∘ S₀_K) i = 0 := by
    have hterm : ∀ i : Fin m, SymmetricAlgebra.algebraMapInv (x i).1 • (J₀.mkQ ∘ S₀_K) i =
        J₀.mkQ ⟨(x i).1 * (S₀_K i).1, ρ.mul_mem_symmetricAlgebraSemiInvariants_of_mem_invariants
          (hP.adjoin_le_invariants (x i).2) (S₀_K i).2⟩ := fun i ↦ (hπQ_mul (x i) (S₀_K i)).symm
    simp_rw [hterm, ← map_sum]
    have hzero_N₀ : (∑ i : Fin m, (⟨(x i).1 * (S₀_K i).1,
        ρ.mul_mem_symmetricAlgebraSemiInvariants_of_mem_invariants
          (hP.adjoin_le_invariants (x i).2) (S₀_K i).2⟩ :
            ρ.symmetricAlgebraSemiInvariants χ)) = 0 := by
      apply Subtype.ext; rw [Submodule.coe_sum]; exact hx_val
    rw [hzero_N₀, map_zero]
  have hc0 : SymmetricAlgebra.algebraMapInv (x j).1 = 0 := Fintype.linearIndependent_iff.mp hli_Q
      (fun i ↦ SymmetricAlgebra.algebraMapInv (x i).1) hπ_sum j
  change (x j).1 ∈ (HomogeneousIdeal.irrelevant Hsub).toIdeal
  rwa [toIdeal_irrelevant_eq_ker_algebraMapInv, RingHom.mem_ker]

private theorem exists_quotient_lifts_semiInvariants (hP : ρ.IsPrimaryInvariantSystem P d)
    (χ : G →* Kˣ) :
    ∃ (m : ℕ) (e : Fin m → ℕ) (S₀_K : Fin m → ρ.symmetricAlgebraSemiInvariants χ),
      (∀ j, (S₀_K j : SymmetricAlgebra K M) ∈ homogeneousSubmodule K M (e j)) ∧
        LinearIndependent (Algebra.adjoin K (Set.range P)) (hP.liftSemi χ ∘ S₀_K) ∧
        Submodule.span (Algebra.adjoin K (Set.range P))
          (Set.range (hP.liftSemi χ ∘ S₀_K)) = ⊤ := by
  classical
  let R₀ := Algebra.adjoin K (Set.range P); let N := hP.semiInvariantsSubmodule χ
  let N₀ : Submodule K (SymmetricAlgebra K M) := ρ.symmetricAlgebraSemiInvariants χ
  let Hsub := homogeneousSubmodule K M
  let m₀ : Ideal R₀ := (HomogeneousIdeal.irrelevant Hsub).toIdeal.under R₀
  let J₀ : Submodule K N₀ := Submodule.span K {x : N₀ | ∃ r ∈ m₀, ∃ z : N₀, x.1 = r.1 * z.1}
  let Q := N₀ ⧸ J₀; let πQ : N₀ →ₗ[K] Q := J₀.mkQ
  let ε : SymmetricAlgebra K M →ₐ[K] K := SymmetricAlgebra.algebraMapInv
  have hε_mem : ∀ r : R₀, r - algebraMap K R₀ (ε r.1) ∈ m₀ := fun r ↦ by
    change (r.1 - algebraMap K (SymmetricAlgebra K M) (ε r.1)) ∈
      (HomogeneousIdeal.irrelevant Hsub).toIdeal
    rw [toIdeal_irrelevant_eq_ker_algebraMapInv, RingHom.mem_ker]
    change ε (r.1 - algebraMap K (SymmetricAlgebra K M) (ε r.1)) = 0
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have hπQ_mul : ∀ (r : R₀) (x : N₀),
      πQ ⟨r.1 * x.1, ρ.mul_mem_symmetricAlgebraSemiInvariants_of_mem_invariants
        (hP.adjoin_le_invariants r.2) x.2⟩ = ε r.1 • πQ x := fun r x ↦
    (Submodule.Quotient.eq J₀).mpr <| Submodule.subset_span
      ⟨r - algebraMap K R₀ (ε r.1), hε_mem r, x, by
        change r.1 * x.1 - ε r.1 • x.1 = (r.1 - algebraMap K (SymmetricAlgebra K M) (ε r.1)) * x.1
        rw [sub_mul, Algebra.smul_def]⟩
  have := hP.finite_semiInvariants χ; obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R₀) (M := N)
  let s_hom : Finset (N₀ × ℕ) := s.biUnion fun w ↦
    (DirectSum.decompose Hsub w.1).support.image fun k ↦
      (⟨(DirectSum.decompose Hsub w.1 k : SymmetricAlgebra K M),
        (ρ.decompose_mem_symmetricAlgebraSemiInvariants_iff χ w.1).mp
          ((hP.mem_semiInvariantsSubmodule χ w.1).mp w.2) k⟩, k)
  let s_Q : Finset Q := s_hom.image fun p ↦ πQ p.1
  have hspan_sQ : Submodule.span K (s_Q : Set Q) = ⊤ := eq_top_iff.mpr fun q _ ↦ by
    obtain ⟨y₀, rfl⟩ := Submodule.Quotient.mk_surjective J₀ q
    let toN₀ : N → N₀ := fun y ↦ ⟨y.1, (hP.mem_semiInvariantsSubmodule χ y.1).mp y.2⟩
    have hmem_s : ∀ w ∈ s, πQ (toN₀ w) ∈ Submodule.span K (s_Q : Set Q) := fun w hw ↦ by
      have hw_sum : toN₀ w = ∑ k ∈ (DirectSum.decompose Hsub w.1).support,
          (⟨(DirectSum.decompose Hsub w.1 k : SymmetricAlgebra K M),
            (ρ.decompose_mem_symmetricAlgebraSemiInvariants_iff χ w.1).mp (toN₀ w).2 k⟩ : N₀) := by
        apply Subtype.ext; rw [Submodule.coe_sum]
        exact (DirectSum.sum_support_decompose Hsub w.1).symm
      rw [hw_sum, map_sum]; refine Submodule.sum_mem _ fun k hk ↦ Submodule.subset_span ?_
      exact Finset.mem_coe.mpr <| Finset.mem_image.mpr
        ⟨(_, k), Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_image_of_mem _ hk⟩, rfl⟩
    have hrec : ∀ w ∈ Submodule.span R₀ (s : Set N),
        πQ (toN₀ w) ∈ Submodule.span K (s_Q : Set Q) := fun w hw ↦
      Submodule.span_induction hmem_s
        (by
          have h0 : toN₀ 0 = 0 := Subtype.ext Submodule.coe_zero
          rw [h0, map_zero]; exact Submodule.zero_mem _)
        (fun a b _ _ ha hb ↦ by
          have hadd : toN₀ (a + b) = toN₀ a + toN₀ b := Subtype.ext (Submodule.coe_add a b)
          rw [hadd, map_add]; exact add_mem ha hb)
        (fun r x _ hx ↦ by
          have hsmul : toN₀ (r • x) = ⟨r.1 * (toN₀ x).1,
              ρ.mul_mem_symmetricAlgebraSemiInvariants_of_mem_invariants
                (hP.adjoin_le_invariants r.2) (toN₀ x).2⟩ :=
            Subtype.ext (hP.coe_smul_semiInvariantsSubmodule χ r x)
          rw [hsmul, hπQ_mul]; exact Submodule.smul_mem _ (ε r.1) hx) hw
    exact hrec ⟨y₀.1, (hP.mem_semiInvariantsSubmodule χ y₀.1).mpr y₀.2⟩ (hs ▸ Submodule.mem_top)
  obtain ⟨t, hts, htspan, htli⟩ := exists_linearIndependent K (s_Q : Set Q); rw [hspan_sQ] at htspan
  have : Finite t := (s_Q.finite_toSet.subset hts).to_subtype
  obtain ⟨m, ⟨eqv'⟩⟩ := Finite.exists_equiv_fin t; let eqv : Fin m ≃ t := eqv'.symm
  have hex_lift : ∀ z : t, ∃ (d_y : ℕ) (y : N₀), y.1 ∈ Hsub d_y ∧ πQ y = z.1 := fun z ↦ by
    obtain ⟨⟨y, d_y⟩, hp_mem, hp_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hts z.2))
    obtain ⟨_, _, hk_img⟩ := Finset.mem_biUnion.mp hp_mem
    obtain ⟨k, _, hk_eq⟩ := Finset.mem_image.mp hk_img
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk_eq; exact ⟨k, _, SetLike.coe_mem _, hp_eq⟩
  choose e_t S_t hS_t hπ_t using hex_lift
  let e : Fin m → ℕ := e_t ∘ eqv; let S₀_K : Fin m → N₀ := S_t ∘ eqv
  have hS₀_hom : ∀ j : Fin m, (S₀_K j).1 ∈ Hsub (e j) := fun j ↦ hS_t (eqv j)
  have hπ_eq : πQ ∘ S₀_K = ((↑) : t → Q) ∘ eqv := funext fun j ↦ hπ_t (eqv j)
  have hli_Q : LinearIndependent K (πQ ∘ S₀_K) := hπ_eq ▸ htli.comp eqv eqv.injective
  have hspan_Q : Submodule.span K (Set.range (πQ ∘ S₀_K)) = ⊤ := by
    rw [hπ_eq, Set.range_comp, Equiv.range_eq_univ, Set.image_univ, Subtype.range_coe, htspan]
  have hquot : ∀ y : N₀, ∃ c : Fin m → K, y - ∑ j : Fin m, c j • S₀_K j ∈ J₀ := fun y ↦ by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp
      (hspan_Q ▸ Submodule.mem_top : πQ y ∈ _)
    refine ⟨c, (Submodule.Quotient.mk_eq_zero J₀).mp ?_⟩
    change πQ (y - ∑ j : Fin m, c j • S₀_K j) = 0; rw [map_sub, map_sum, sub_eq_zero]
    exact (Finset.sum_congr rfl fun j _ ↦ LinearMap.map_smul πQ (c j) (S₀_K j)).trans hc |>.symm
  have hspan_R₀ := span_semiInvariants_eq_top_of_quotient hP χ S₀_K hS₀_hom hquot
  have hli_R₀ := linearIndependent_semiInvariants_of_quotient hP χ S₀_K hspan_R₀ J₀ hπQ_mul hli_Q
  exact ⟨m, e, S₀_K, hS₀_hom, hli_R₀, hspan_R₀⟩

/-- **Hironaka homogeneous secondary basis for semi-invariants:** when `#G` is invertible in `K`,
`hP.semiInvariantsSubmodule χ` admits a finite `Algebra.adjoin K (Set.range P)`-basis of
homogeneous elements of degrees `e : Fin m → ℕ`. -/
theorem exists_homogeneous_basis_semiInvariants (hP : ρ.IsPrimaryInvariantSystem P d)
    (χ : G →* Kˣ) :
    ∃ (m : ℕ) (e : Fin m → ℕ)
      (S : Module.Basis (Fin m) (Algebra.adjoin K (Set.range P)) (hP.semiInvariantsSubmodule χ)),
      ∀ j, (S j : SymmetricAlgebra K M) ∈ homogeneousSubmodule K M (e j) := by
  obtain ⟨m, e, S₀_K, hS₀_hom, hli_R₀, hspan_R₀⟩ := exists_quotient_lifts_semiInvariants hP χ
  refine ⟨m, e, Module.Basis.mk hli_R₀ hspan_R₀.ge, fun j ↦ ?_⟩
  rw [Module.Basis.mk_apply]; exact hS₀_hom j

/-- **Hironaka freeness for semi-invariants:** when `#G` is invertible in `K`,
`hP.semiInvariantsSubmodule χ` is a free `Algebra.adjoin K (Set.range P)`-module. -/
theorem free_symmetricAlgebraSemiInvariants (hP : ρ.IsPrimaryInvariantSystem P d) (χ : G →* Kˣ) :
    Module.Free (Algebra.adjoin K (Set.range P)) (hP.semiInvariantsSubmodule χ) := by
  obtain ⟨_, _, S, _⟩ := hP.exists_homogeneous_basis_semiInvariants χ; exact Module.Free.of_basis S

/-- **Hironaka homogeneous secondary basis for invariants:** when `#G` is invertible in `K`,
`hP.invariantsSubmodule` admits a finite `Algebra.adjoin K (Set.range P)`-basis of homogeneous
elements of degrees `e : Fin m → ℕ`. -/
theorem exists_homogeneous_basis_invariants (hP : ρ.IsPrimaryInvariantSystem P d) :
    ∃ (m : ℕ) (e : Fin m → ℕ)
      (S : Module.Basis (Fin m) (Algebra.adjoin K (Set.range P)) hP.invariantsSubmodule),
      ∀ j, (S j : SymmetricAlgebra K M) ∈ homogeneousSubmodule K M (e j) := by
  obtain ⟨m, e, S, hS⟩ := hP.exists_homogeneous_basis_semiInvariants 1
  let eqvSub : hP.semiInvariantsSubmodule 1 ≃ₗ[Algebra.adjoin K (Set.range P)]
      hP.invariantsSubmodule := LinearEquiv.ofEq _ _ hP.semiInvariantsSubmodule_one
  exact ⟨m, e, S.map eqvSub, fun j ↦ by simpa [eqvSub] using hS j⟩

/-- **Hironaka freeness for invariants:** when `#G` is invertible in `K`, `hP.invariantsSubmodule`
is a free `Algebra.adjoin K (Set.range P)`-module. -/
theorem free_symmetricAlgebraInvariants (hP : ρ.IsPrimaryInvariantSystem P d) :
    Module.Free (Algebra.adjoin K (Set.range P)) hP.invariantsSubmodule := by
  obtain ⟨_, _, S, _⟩ := hP.exists_homogeneous_basis_invariants; exact Module.Free.of_basis S

end HomogeneousBasis

section UniqueExpansion

variable {R G M ι κ : Type*} [CommRing R] [Monoid G] [AddCommMonoid M] [Module R M] [Fintype κ]
  {ρ : Representation R G M} {P : ι → SymmetricAlgebra R M} {d : ι → ℕ}

/-- **Unique polynomial expansion for semi-invariants:** given any finite
`Algebra.adjoin R (Set.range P)`-basis `S` of `hP.semiInvariantsSubmodule χ`, every
`p ∈ ρ.symmetricAlgebraSemiInvariants χ` writes uniquely as
`∑ j, MvPolynomial.aeval P (f j) * S j` for `f : κ → MvPolynomial ι R`. -/
theorem existsUnique_aeval_mul_semiInvariants (hP : ρ.IsPrimaryInvariantSystem P d) {χ : G →* Rˣ}
    (S : Module.Basis κ (Algebra.adjoin R (Set.range P)) (hP.semiInvariantsSubmodule χ))
    {p : SymmetricAlgebra R M} (hp : p ∈ ρ.symmetricAlgebraSemiInvariants χ) :
    ∃! f : κ → MvPolynomial ι R,
      p = ∑ j : κ, MvPolynomial.aeval P (f j) * (S j : SymmetricAlgebra R M) := by
  classical
  let y : hP.semiInvariantsSubmodule χ := ⟨p, (hP.mem_semiInvariantsSubmodule χ p).mpr hp⟩
  refine ⟨fun j ↦ hP.adjoinEquiv.symm (S.repr y j), ?_, fun f hf ↦ ?_⟩
  · dsimp only; have hval := congrArg (hP.semiInvariantsSubmodule χ).subtype (S.sum_repr y).symm
    rw [map_sum] at hval; refine hval.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    change ((S.repr y j • S j : hP.semiInvariantsSubmodule χ) : SymmetricAlgebra R M) = _
    rw [hP.coe_smul_semiInvariantsSubmodule, ← hP.coe_adjoinEquiv_apply,
      AlgEquiv.apply_symm_apply]
  · funext j
    have hy_f : y = ∑ k : κ, hP.adjoinEquiv (f k) • S k := Subtype.ext <| by
      change p = _; rw [hf, Submodule.coe_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hP.coe_smul_semiInvariantsSubmodule, hP.coe_adjoinEquiv_apply]
    have hrepr : S.repr y j = hP.adjoinEquiv (f j) := by
      have happ : ∀ s : Finset κ, (∑ k ∈ s, S.repr (hP.adjoinEquiv (f k) • S k)) j =
          ∑ k ∈ s, S.repr (hP.adjoinEquiv (f k) • S k) j := fun s ↦
        Finset.induction_on s rfl fun a s ha ih ↦ by
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]
      have hsum_repr : S.repr (∑ k, hP.adjoinEquiv (f k) • S k) =
          ∑ k, S.repr (hP.adjoinEquiv (f k) • S k) := map_sum S.repr.toAddMonoidHom _ _
      rw [hy_f, hsum_repr, happ Finset.univ]
      refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_)
        fun hnj ↦ absurd (Finset.mem_univ j) hnj).trans ?_
      · change S.repr (hP.adjoinEquiv (f k) • S k) j = 0
        rw [S.repr.map_smul, S.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
          Finsupp.single_eq_of_ne hkj.symm]
      · change S.repr (hP.adjoinEquiv (f j) • S j) j = hP.adjoinEquiv (f j)
        rw [S.repr.map_smul, S.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
          Finsupp.single_eq_same]
    rw [hrepr, AlgEquiv.symm_apply_apply]

/-- **Unique polynomial expansion for invariants:** given any finite
`Algebra.adjoin R (Set.range P)`-basis `S` of `hP.invariantsSubmodule`, every
`p ∈ ρ.symmetricAlgebraInvariants` writes uniquely as `∑ j, MvPolynomial.aeval P (f j) * S j`. -/
theorem existsUnique_aeval_mul_invariants (hP : ρ.IsPrimaryInvariantSystem P d)
    (S : Module.Basis κ (Algebra.adjoin R (Set.range P)) hP.invariantsSubmodule)
    {p : SymmetricAlgebra R M} (hp : p ∈ ρ.symmetricAlgebraInvariants) :
    ∃! f : κ → MvPolynomial ι R,
      p = ∑ j : κ, MvPolynomial.aeval P (f j) * (S j : SymmetricAlgebra R M) := by
  let eqvSub : hP.invariantsSubmodule ≃ₗ[Algebra.adjoin R (Set.range P)]
      hP.semiInvariantsSubmodule 1 := LinearEquiv.ofEq _ _ hP.semiInvariantsSubmodule_one.symm
  have hp1 : p ∈ ρ.symmetricAlgebraSemiInvariants 1 := by simpa using hp
  simpa [eqvSub] using hP.existsUnique_aeval_mul_semiInvariants (S.map eqvSub) hp1

end UniqueExpansion

/-! ### 2. Weighted Hilbert Series Identity -/

section HilbertSeries

private lemma sum_univ_dite_le {κ α : Type*} [Fintype κ] [AddCommMonoid α] (e : κ → ℕ) (n : ℕ)
    [DecidablePred fun j : κ ↦ e j ≤ n] (F : (j : κ) → e j ≤ n → α) :
    (∑ j : κ, if h : e j ≤ n then F j h else 0) = ∑ j : {j : κ // e j ≤ n}, F j.1 j.2 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : κ ↦ e j ≤ n)]
  have h0 : ∑ j ∈ Finset.univ.filter (fun j : κ ↦ ¬e j ≤ n),
      (if h : e j ≤ n then F j h else 0) = 0 := Finset.sum_eq_zero fun j hj ↦
    dite_eq_right_iff.mpr fun hle ↦ absurd hle (Finset.mem_filter.mp hj).2
  rw [h0, add_zero, ← Finset.sum_coe_sort]; exact Fintype.sum_equiv
    (Equiv.subtypeEquivRight fun j ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ j)))
    _ _ fun j ↦ by simp only [(Finset.mem_filter.mp j.2).2, ↓reduceDIte]; rfl

variable {K G M ι κ : Type*} [Field K] [Group G] [AddCommGroup M] [Module K M] [Fintype ι]
  [Fintype κ] {ρ : Representation K G M} {P : ι → SymmetricAlgebra K M} {d : ι → ℕ}

/-- **Hilbert series of semi-invariants from a homogeneous Hironaka basis:** the Hilbert series of
`ρ.symmetricAlgebraSemiInvariants χ` times `∏ i, (1 - X ^ d i)` equals `∑ j, X ^ e j`. -/
theorem mk_finrank_semiInvariants_mul_prod_one_sub_X_pow (hP : ρ.IsPrimaryInvariantSystem P d)
    {χ : G →* Kˣ} {e : κ → ℕ}
    (S : Module.Basis κ (Algebra.adjoin K (Set.range P)) (hP.semiInvariantsSubmodule χ))
    (hS : ∀ j, (S j : SymmetricAlgebra K M) ∈ homogeneousSubmodule K M (e j)) :
    PowerSeries.mk (fun n ↦
        (Module.finrank K ↥(ρ.symmetricAlgebraSemiInvariants χ ⊓ homogeneousSubmodule K M n) : K)) *
      ∏ i, (1 - PowerSeries.X ^ d i) = ∑ j : κ, PowerSeries.X ^ e j := by
  classical
  let Hsub := homogeneousSubmodule K M; let Semi := ρ.symmetricAlgebraSemiInvariants χ
  let WSub (k : ℕ) := MvPolynomial.weightedHomogeneousSubmodule K d k
  let mPos : ι → ℕ+ := fun i ↦ ⟨d i, hP.pos i⟩
  let eqvW (k : ℕ) : WSub k ≃ₗ[K] ({w : ι →₀ ℕ // Finsupp.weight d w = k} →₀ K) :=
    (LinearEquiv.ofEq _ _ (MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported
      K d k)).trans (AddMonoidAlgebra.supportedEquivFinsupp _)
  have hW_fin : ∀ k : ℕ, Module.Finite K (WSub k) := fun k ↦ by
    let antiSet : Set (ι →₀ ℕ) := ↑(Finset.univ.weightedFinsuppAntidiag mPos k)
    have : Finite {w : ι →₀ ℕ // Finsupp.weight d w = k} := Finite.of_equiv antiSet
      (Equiv.subtypeEquivRight fun w ↦ by
        change w ∈ Finset.univ.weightedFinsuppAntidiag mPos k ↔ _
        rw [Finset.mem_weightedFinsuppAntidiag]
        simp [mPos, Finsupp.weight_apply, Finsupp.sum_fintype, mul_comm])
    have : Module.Finite K ({w : ι →₀ ℕ // Finsupp.weight d w = k} →₀ K) :=
      Module.Finite.of_basis Finsupp.basisSingleOne
    exact Module.Finite.equiv (eqvW k).symm
  have hW_card : ∀ k : ℕ, Module.finrank K (WSub k) =
      Nat.card {w : ι →₀ ℕ // Finsupp.weight d w = k} := fun k ↦
    (eqvW k).finrank_eq.trans (Module.finrank_eq_nat_card_basis Finsupp.basisSingleOne)
  have hpiece_eq : ∀ n : ℕ, Module.finrank K ↥(Semi ⊓ Hsub n) =
      ∑ j : {j : κ // e j ≤ n}, Module.finrank K (WSub (n - e j.1)) := fun n ↦ by
    let ev := MvPolynomial.aeval (R := K) P
    let φ_to : ((j : {j : κ // e j ≤ n}) → WSub (n - e j.1)) →ₗ[K] ↥(Semi ⊓ Hsub n) :=
      { toFun := fun g ↦ ⟨∑ j : {j : κ // e j ≤ n}, ev (g j).1 * (S j.1).1,
          ⟨Submodule.sum_mem Semi fun j _ ↦
              ρ.mul_mem_symmetricAlgebraSemiInvariants_of_mem_invariants
                (hP.adjoin_le_invariants (hP.coe_adjoinEquiv_apply (g j).1 ▸
                  (hP.adjoinEquiv (g j).1).2))
                ((hP.mem_semiInvariantsSubmodule χ _).mp (S j.1).2),
            Submodule.sum_mem (Hsub n) fun j _ ↦ by
              have hg_hom : ev (g j).1 ∈ Hsub (n - e j.1) :=
                ((MvPolynomial.mem_weightedHomogeneousSubmodule K d (n - e j.1) (g j).1).mp
                  (g j).2).aeval_mem hP.mem_homogeneous
              simpa only [Nat.sub_add_cancel j.2] using SetLike.GradedMul.mul_mem hg_hom (hS j.1)⟩⟩
        map_add' := fun g₁ g₂ ↦ Subtype.ext <| by
          dsimp only [Submodule.coe_add]; rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by
            change ev ((g₁ j).1 + (g₂ j).1) * _ = _; rw [map_add, add_mul]
        map_smul' := fun c g ↦ Subtype.ext <| by
          dsimp only [RingHom.id_apply, SetLike.val_smul]; rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by
            change ev (c • (g j).1) * _ = _; rw [map_smul, smul_mul_assoc] }
    have hbij : Function.Bijective φ_to := by
      refine ⟨fun g₁ g₂ hg ↦ ?_, fun ⟨p, hp_semi, hp_hom⟩ ↦ ?_⟩
      · have hzero_diff : (0 : SymmetricAlgebra K M) = ∑ j : κ,
            ev (if h : e j ≤ n then (g₁ ⟨j, h⟩ - g₂ ⟨j, h⟩).1 else 0) * (S j).1 := by
          have hsub : ∑ j : {j : κ // e j ≤ n}, ev (g₁ j - g₂ j).1 * (S j.1).1 = 0 := by
            have hval := sub_eq_zero.mpr (congrArg Subtype.val hg)
            change (∑ j : {j : κ // e j ≤ n}, ev (g₁ j).1 * (S j.1).1) -
              (∑ j : {j : κ // e j ≤ n}, ev (g₂ j).1 * (S j.1).1) = 0 at hval
            rw [← Finset.sum_sub_distrib] at hval
            exact (Finset.sum_congr rfl fun j _ ↦ by
              rw [Submodule.coe_sub, map_sub, sub_mul]).trans hval
          have hite : (∑ j : κ, ev (if h : e j ≤ n then (g₁ ⟨j, h⟩ - g₂ ⟨j, h⟩).1 else 0) *
              (S j).1) = ∑ j : {j : κ // e j ≤ n}, ev (g₁ j - g₂ j).1 * (S j.1).1 := by
            rw [← sum_univ_dite_le e n (fun j h ↦ ev (g₁ ⟨j, h⟩ - g₂ ⟨j, h⟩).1 * (S j).1)]
            refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs
            · rfl
            · rw [map_zero, zero_mul]
          exact (hite.trans hsub).symm
        have huniq := (hP.existsUnique_aeval_mul_semiInvariants S Semi.zero_mem).unique hzero_diff
          (Finset.sum_eq_zero fun _ _ ↦ by rw [map_zero, zero_mul]).symm
        funext j; apply Subtype.ext; have hj := congrFun huniq j.1
        simp only [j.2, ↓reduceDIte, Submodule.coe_sub] at hj; exact sub_eq_zero.mp hj
      · obtain ⟨f, hf, _⟩ := hP.existsUnique_aeval_mul_semiInvariants S hp_semi
        let wComp := MvPolynomial.weightedHomogeneousComponent (R := K) d
        let g : (j : {j : κ // e j ≤ n}) → WSub (n - e j.1) := fun j ↦
          ⟨wComp (n - e j.1) (f j.1), MvPolynomial.weightedHomogeneousComponent_mem d (f j.1) _⟩
        refine ⟨g, Subtype.ext ?_⟩; dsimp only [φ_to, g]
        conv_rhs =>
          rw [← DirectSum.decompose_of_mem_same Hsub hp_hom, ← GradedRing.proj_apply, hf, map_sum]
        symm; refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
          (sum_univ_dite_le e n fun j _ ↦ ev (wComp (n - e j) (f j)) * (S j).1)
        rw [GradedRing.proj_apply, DirectSum.coe_decompose_mul_of_right_mem Hsub n (hS j)]
        by_cases h : e j ≤ n
        · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd h hnot),
            dite_eq_left_iff.mpr (fun hnot ↦ absurd h hnot),
            TauCeti.GradedAlgebra.aeval_weightedHomogeneousComponent Hsub hP.mem_homogeneous
              (f j) (n - e j)]
        · rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle h),
            dite_eq_right_iff.mpr (fun hle ↦ absurd hle h)]
    exact (LinearEquiv.ofBijective φ_to hbij).symm.finrank_eq.trans (Module.finrank_pi_fintype K)
  have hseries : PowerSeries.mk (fun n ↦ (Module.finrank K ↥(Semi ⊓ Hsub n) : K)) =
      (∑ j : κ, PowerSeries.X ^ e j) *
        PowerSeries.mk (fun k ↦ (Nat.card {w : ι →₀ ℕ // Finsupp.weight d w = k} : K)) := by
    ext n; rw [PowerSeries.coeff_mk, hpiece_eq n, Nat.cast_sum, Finset.sum_mul, map_sum]
    simp only [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk, hW_card]; symm
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
      (sum_univ_dite_le e n fun j _ ↦ (Nat.card {w : ι →₀ ℕ // Finsupp.weight d w = n - e j} : K))
    by_cases h : e j ≤ n
    · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd h hnot),
        dite_eq_left_iff.mpr (fun hnot ↦ absurd h hnot)]
    · rw [ite_eq_right_iff.mpr (fun hle ↦ absurd hle h),
        dite_eq_right_iff.mpr (fun hle ↦ absurd hle h)]
  rw [hseries, mul_assoc,
    PowerSeries.mk_natCard_weight_mul_prod_one_sub_X_pow fun i ↦ (hP.pos i).ne', mul_one]

/-- **Hilbert series of invariants from a homogeneous Hironaka basis:** the Hilbert series of
`ρ.symmetricAlgebraInvariants` times `∏ i, (1 - X ^ d i)` equals `∑ j, X ^ e j`. -/
theorem mk_finrank_invariants_mul_prod_one_sub_X_pow (hP : ρ.IsPrimaryInvariantSystem P d)
    {e : κ → ℕ} (S : Module.Basis κ (Algebra.adjoin K (Set.range P)) hP.invariantsSubmodule)
    (hS : ∀ j, (S j : SymmetricAlgebra K M) ∈ homogeneousSubmodule K M (e j)) :
    PowerSeries.mk (fun n ↦
        (Module.finrank K ↥(Subalgebra.toSubmodule ρ.symmetricAlgebraInvariants ⊓
          homogeneousSubmodule K M n) : K)) *
      ∏ i, (1 - PowerSeries.X ^ d i) = ∑ j : κ, PowerSeries.X ^ e j := by
  let eqvSub : hP.invariantsSubmodule ≃ₗ[Algebra.adjoin K (Set.range P)]
      hP.semiInvariantsSubmodule 1 := LinearEquiv.ofEq _ _ hP.semiInvariantsSubmodule_one.symm
  rw [← ρ.symmetricAlgebraSemiInvariants_one]
  exact hP.mk_finrank_semiInvariants_mul_prod_one_sub_X_pow (S.map eqvSub) fun j ↦ by
    simpa [eqvSub] using hS j

end HilbertSeries

end IsPrimaryInvariantSystem

end HironakaDecomposition

end Representation

end
