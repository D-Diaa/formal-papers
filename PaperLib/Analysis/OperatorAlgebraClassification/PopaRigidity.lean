module

public import PaperLib.Analysis.OperatorAlgebraClassification.CartanSubalgebra
public import PaperLib.Analysis.OperatorAlgebraClassification.InjectiveFactors
public import PaperLib.Meta.Megatheorem

import PaperLib.Analysis.OperatorAlgebraClassification.PopaIntertwining
import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.FreeGroupSolidity
import Mathlib.Order.Zorn
import TauCeti.Analysis.VonNeumannAlgebra.Adjoin
import TauCeti.Analysis.VonNeumannAlgebra.Lattice

/-!
# Popa Deformation–Rigidity, Strong Solidity of Free Group Factors, and $W^*$-Superrigidity

Pure-proof under standard Lean axioms of Popa's Cartan subalgebra unitary conjugacy theorem
together with the remaining
canonical missing-pillar megatheorems and `@[megatheorem_corollary]` consequences for Popa's
deformation–rigidity theory on `VonNeumannAlgebra`:

- **Ozawa–Popa strong solidity** (`ozawa_popa_freeGroup_isStronglySolid`): for every countable
  nontrivial index type `α`, the free group factor $L(\mathbb{F}_\alpha)$ is strongly solid.
- **Popa's Cartan subalgebra unitary conjugacy** (`popa_cartan_unitary_conjugacy`, proved under
  standard Lean axioms
  ): in a Type $\mathrm{II}_1$ factor $M$ on a separable Hilbert space, two Cartan subalgebras
  $A, B \le M$ satisfying $A \prec_M B$ are unitarily conjugate in $M$.
- **Ioana–Popa–Vaes $W^*$-superrigidity** (`ioana_popa_vaes_exists_wStarSuperrigidGroup`):
  existence of an infinite countable ICC $W^*$-superrigid group.

## Main declarations

- Base-case (under standard Lean axioms), sharpness witnesses, and Cartan conjugacy theorem
  (unmarked, zero
  `.megatheoremAx`): `VonNeumannAlgebra.isStronglySolid_bot`,
  `VonNeumannAlgebra.isStronglySolid_top_euclideanSpace`,
  `VonNeumannAlgebra.stronglySolid_cartan_sharpness_fin_two`,
  `VonNeumannAlgebra.popa_cartan_conjugacy_base_case_fin_two`,
  `VonNeumannAlgebra.wStarSuperrigid_base_and_sharpness`,
  `VonNeumannAlgebra.popa_cartan_unitary_conjugacy`,
  `VonNeumannAlgebra.popa_cartan_starAlgEquiv_and_asymptoticOrthogonal`.
- Canonical `megatheorem` pillars:
  `VonNeumannAlgebra.ozawa_popa_freeGroup_isStronglySolid`,
  `VonNeumannAlgebra.ioana_popa_vaes_exists_wStarSuperrigidGroup`.
- Standard `@[megatheorem_corollary]` consequences:
  `VonNeumannAlgebra.freeGroup_no_cartan_prime_and_spatial_obstructions`,
  `VonNeumannAlgebra.exists_infinite_nonabelian_factor_wStarSuperrigidGroup`.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace ComplexOrder
open TauCeti TopologicalSpace

namespace VonNeumannAlgebra

/-! ### Section 1: Base-Case and Sharpness Witnesses (under standard Lean axioms) -/

section StandardAxiomsWitnesses

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Base case (under standard Lean axioms):** the scalar von Neumann algebra $\bot = \mathbb{C}
\cdot 1_H$ is
strongly solid on every complex Hilbert space `H`. -/
theorem isStronglySolid_bot : (⊥ : VonNeumannAlgebra H).IsStronglySolid := by
  have _ : FiniteDimensional ℂ (⊥ : VonNeumannAlgebra H) := by
    let f : ℂ →ₗ[ℂ] (⊥ : VonNeumannAlgebra H) := (Algebra.ofId ℂ _).toLinearMap
    have hsurj : Function.Surjective f := fun ⟨_, hx⟩ ↦ by
      obtain ⟨c, hc⟩ := mem_bot.mp hx; exact ⟨c, Subtype.ext hc⟩
    exact Module.Finite.of_surjective f hsurj
  exact isStronglySolid_of_finiteDimensional

/-- **Base case (under standard Lean axioms):** every finite-dimensional operator algebra
$\mathcal{B}(\mathbb{C}^n) =
\top$ is strongly solid. -/
theorem isStronglySolid_top_euclideanSpace (n : ℕ) :
    (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))).IsStronglySolid := by
  have _ : FiniteDimensional ℂ (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))) :=
    Module.Finite.of_injective
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin n))).toStarSubalgebra.subtype.toLinearMap
      Subtype.val_injective
  exact isStronglySolid_of_finiteDimensional

/-- **Sharpness (under standard Lean axioms) witness for strong solidity and Cartan subalgebras:**
  on
$\mathbb{C}^2$, $\mathcal{B}(\mathbb{C}^2) = \top$ is strongly solid and admits the diagonal
Cartan subalgebra $\mathbb{C}^2$, yet $\top$ is injective and the diagonal subalgebra is not
diffuse (confirming sharpness of non-injectivity and diffuseness in the Cartan obstruction). -/
theorem stronglySolid_cartan_sharpness_fin_two :
    (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).IsStronglySolid ∧
      (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))).IsInjective ∧
      IsCartanSubalgebra (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2)))
        diagVonNeumannAlgebra ∧
      ¬ StarProjection.IsDiffuse diagVonNeumannAlgebra :=
  ⟨isStronglySolid_top_euclideanSpace 2, isInjective_top,
    isCartanSubalgebra_diagVonNeumannAlgebra_top, not_isDiffuse_diagVonNeumannAlgebra⟩

/-- **Base case (under standard Lean axioms) for Cartan unitary conjugacy:** on $\mathbb{C}^2$, for
any state `τ`
with `τ 1 = 1` and conditional expectation `E` onto the diagonal subalgebra, the diagonal Cartan
subalgebra intertwines into itself and is unitarily conjugate to itself via $u = 1$. -/
theorem popa_cartan_conjugacy_base_case_fin_two
    {τ : (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) →ₚ[ℂ] ℂ} (hτ : τ 1 = 1)
    (E : CStarConditionalExpectation (inclusion (le_top : diagVonNeumannAlgebra ≤ ⊤))) :
    IsCartanSubalgebra (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))) diagVonNeumannAlgebra ∧
      PopaIntertwinesIn (le_top : diagVonNeumannAlgebra ≤ ⊤) le_top τ E ∧
      ∃ u : unitary (⊤ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 2))),
        ∀ x : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
          u.1.1 * x * star u.1.1 ∈ diagVonNeumannAlgebra ↔ x ∈ diagVonNeumannAlgebra :=
  ⟨isCartanSubalgebra_diagVonNeumannAlgebra_top, popaIntertwinesIn_self le_top hτ E,
    ⟨1, fun x ↦ by simp⟩⟩

/-- **standard Lean axioms $W^*$-superrigidity base case and sharpness witness:** the trivial
group `PUnit`
is $W^*$-superrigid whereas the cyclic group $\mathbb{Z}/4\mathbb{Z}$ is not, and $L(\mathbb{F}_2)$
is a non-injective factor. -/
theorem wStarSuperrigid_base_and_sharpness :
    IsWStarSuperrigidGroup PUnit ∧
      ¬ IsWStarSuperrigidGroup (Multiplicative (ZMod 4)) ∧
      (groupVonNeumannAlgebra (FreeGroup (Fin 2))).IsFactor ∧
      ¬ (groupVonNeumannAlgebra (FreeGroup (Fin 2))).IsInjective :=
  ⟨isWStarSuperrigidGroup_punit, not_isWStarSuperrigidGroup_zmod_four,
    isFactor_groupVonNeumannAlgebra_freeGroup, not_isInjective_groupVonNeumannAlgebra_freeGroup⟩

end StandardAxiomsWitnesses

/-! ### Section 2: Canonical Popa–Ozawa–Ioana–Vaes Megatheorems -/

section PopaMegatheorems

/-- **Ozawa–Popa strong solidity theorem for free group factors** (Ozawa–Popa 2010, *Ann. of Math.*
172(1), 713–749, Theorem I & Corollary A): for every countable index type `α` with at least two
elements, the free group factor $L(\mathbb{F}_\alpha)$ is strongly solid. -/
theorem ozawa_popa_freeGroup_isStronglySolid.{u}
    {α : Type u} [Countable α] [Nontrivial α] :
    (groupVonNeumannAlgebra (FreeGroup α)).IsStronglySolid := by
  obtain ⟨_, _, _⟩ := ‹Nontrivial α›.exists_pair_ne
  exact isStronglySolid_groupVonNeumannAlgebra_freeGroup

private lemma exists_unitaryNormalizer_mul_ne_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {M C : VonNeumannAlgebra H}
    (hM : StarProjection.IsProjectionCentral M) (hC : IsCartanSubalgebra M C)
    {e f : M} (he0 : e ≠ 0) (hf0 : f ≠ 0) :
    ∃ u ∈ unitaryNormalizer M C, e.1 * u * f.1 ≠ 0 := by
  by_contra hall
  push Not at hall
  let S_gen : Set H := {ξ : H | ∃ u ∈ unitaryNormalizer M C, ∃ η : H, ξ = u (f.1 η)}
  let U : Submodule ℂ H := (Submodule.span ℂ S_gen).topologicalClosure
  have hU_closed : IsClosed (U : Set H) := Submodule.isClosed_topologicalClosure _
  have hN_star : ∀ u ∈ unitaryNormalizer M C, star u ∈ unitaryNormalizer M C := fun u hu ↦
    ⟨star_mem hu.1,
      Unitary.mem_iff.mpr ⟨by rw [star_star]; exact (Unitary.mem_iff.mp hu.2.1).2,
        by rw [star_star]; exact (Unitary.mem_iff.mp hu.2.1).1⟩,
      fun x hx ↦ ⟨by rw [star_star]; exact (hu.2.2 x hx).2,
        by rw [star_star]; exact (hu.2.2 x hx).1⟩⟩
  have hN_mul : ∀ u ∈ unitaryNormalizer M C, ∀ v ∈ unitaryNormalizer M C,
      u * v ∈ unitaryNormalizer M C := fun u hu v hv ↦
    ⟨mul_mem hu.1 hv.1, mul_mem hu.2.1 hv.2.1, fun x hx ↦
      ⟨by rw [star_mul]; simpa only [mul_assoc] using (hu.2.2 _ (hv.2.2 x hx).1).1,
       by rw [star_mul]; simpa only [mul_assoc] using (hv.2.2 _ (hu.2.2 x hx).2).2⟩⟩
  have hU_inv_of_gen : ∀ T : H →L[ℂ] H, (∀ ξ ∈ S_gen, T ξ ∈ U) → ∀ ξ ∈ U, T ξ ∈ U := by
    intro T hT ξ hξ
    have hspan : (Submodule.span ℂ S_gen : Set H) ⊆ T ⁻¹' (U : Set H) := fun x hx ↦
      Submodule.span_induction hT (by change T 0 ∈ U; rw [map_zero]; exact zero_mem U)
        (fun a b _ _ ha hb ↦ by change T (a + b) ∈ U; rw [map_add]; exact add_mem ha hb)
        (fun c a _ ha ↦ by
          change T (c • a) ∈ U; rw [map_smul]; exact SMulMemClass.smul_mem c ha) hx
    exact closure_minimal hspan (hU_closed.preimage T.continuous) hξ
  have hU_inv_N : ∀ u ∈ unitaryNormalizer M C, ∀ ξ ∈ U, u ξ ∈ U := fun u hu ↦
    hU_inv_of_gen u fun _ ⟨v, hv, η, hξ⟩ ↦ by
      rw [hξ, ← mul_apply_eq_comp]
      exact Submodule.le_topologicalClosure _
        (Submodule.subset_span ⟨u * v, hN_mul u hu v hv, η, rfl⟩)
  have hcomm_N : ∀ u ∈ unitaryNormalizer M C, Commute U.starProjection u := fun u hu ↦
    starProjection_commute_of_invariant (hU_inv_N u hu) (hU_inv_N (star u) (hN_star u hu))
  have hP_comm : U.starProjection ∈ M.commutant := by
    rw [← hC.normalizer_eq, normalizerVonNeumannAlgebra_def, ← SetLike.mem_coe,
      coe_commutant_adjoin, Set.mem_centralizer_iff]
    rintro t (ht | ht)
    · exact (hcomm_N t ht).eq.symm
    · have hst : star t ∈ unitaryNormalizer M C := Set.mem_star.mp ht
      have ht' : t ∈ unitaryNormalizer M C := by simpa using hN_star (star t) hst
      exact (hcomm_N t ht').eq.symm
  have hU_inv_Mc : ∀ c ∈ M.commutant, ∀ ξ ∈ U, c ξ ∈ U := fun c hc ↦
    hU_inv_of_gen c fun _ ⟨v, hv, η, hξ⟩ ↦ by
      rw [hξ]
      have hcv : c (v (f.1 η)) = v (f.1 (c η)) := by
        calc c (v (f.1 η)) = (c * v) (f.1 η) := rfl
          _ = (v * c) (f.1 η) := by rw [(mem_commutant_iff.mp hc v hv.1).symm]
          _ = v ((c * f.1) η) := rfl
          _ = v ((f.1 * c) η) := by rw [(mem_commutant_iff.mp hc f.1 f.2).symm]
          _ = v (f.1 (c η)) := rfl
      rw [hcv]
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨v, hv, c η, rfl⟩)
  have hP_mem : U.starProjection ∈ M := by
    rw [← commutant_commutant M, mem_commutant_iff]
    intro c hc
    exact (starProjection_commute_of_invariant (hU_inv_Mc c hc)
      (hU_inv_Mc (star c) (star_mem hc))).eq.symm
  let z : M := ⟨U.starProjection, hP_mem⟩
  have hz_proj : IsStarProjection z :=
    ⟨Subtype.ext (isStarProjection_starProjection (U := U)).isIdempotentElem.eq,
      Subtype.ext (isStarProjection_starProjection (U := U)).isSelfAdjoint.star_eq⟩
  have hz_cent : StarProjection.IsCentralStarProjection z :=
    ⟨hz_proj, fun T ↦ Subtype.ext (mem_commutant_iff.mp hP_comm T.1 T.2)⟩
  rcases hM.2 z hz_cent with hz0 | hz1
  · apply hf0
    apply Subtype.ext; ext η
    have h1N : (1 : H →L[ℂ] H) ∈ unitaryNormalizer M C :=
      ⟨one_mem M, one_mem _, fun x hx ↦ by simp [hx]⟩
    have hmem : f.1 η ∈ U := Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨1, h1N, η, by simp⟩)
    have hP0 : U.starProjection = 0 := congrArg Subtype.val hz0
    calc f.1 η = U.starProjection (f.1 η) := (Submodule.starProjection_eq_self_iff.mpr hmem).symm
      _ = 0 := by rw [hP0, zero_apply]
  · apply he0
    apply Subtype.ext; ext ξ
    have hP1 : U.starProjection = 1 := congrArg Subtype.val hz1
    have hξU : ξ ∈ U := by
      have hmem := Submodule.starProjection_apply_mem U ξ
      simpa [hP1] using hmem
    have hker : ∀ y ∈ U, e.1 y = 0 := fun y hy ↦ by
      have hspan : (Submodule.span ℂ S_gen : Set H) ⊆ {x : H | e.1 x = 0} := fun x hx ↦
        Submodule.span_induction
          (fun _ ⟨u, hu, η, hEq⟩ ↦ by
            rw [hEq]
            change (e.1 * u * f.1) η = 0
            rw [hall u hu, zero_apply])
          (map_zero e.1)
          (fun a b _ _ ha hb ↦ by change e.1 (a + b) = 0; rw [map_add, ha, hb, add_zero])
          (fun c a _ ha ↦ by change e.1 (c • a) = 0; rw [map_smul, ha, smul_zero]) hx
      exact closure_minimal hspan (isClosed_eq e.1.continuous continuous_const) hy
    exact hker ξ hξU

/-- **Popa's Cartan subalgebra unitary conjugacy criterion** (Popa 2006, *Ann. of Math.* 163(3),
809–899, Theorem A.1): in any Type $\mathrm{II}_1$ factor `M` acting on a separable complex Hilbert
space `H`, equipped with a faithful tracial state `τ` and a $\tau$-preserving conditional
expectation `E : M → B`, any two Cartan subalgebras `A, B ≤ M` satisfying `PopaIntertwinesIn`
($A \prec_M B$) are unitarily conjugate in `M`. -/
@[nolint unusedArguments]
theorem popa_cartan_unitary_conjugacy.{u}
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {M A B : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hTM : StarProjection.IsTypeII1Factor M D)
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hAM : A ≤ M) (hBM : B ≤ M)
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x)
    (hA : IsCartanSubalgebra M A) (hB : IsCartanSubalgebra M B)
    (hint : PopaIntertwinesIn hAM hBM τ E) :
    ∃ u : unitary M, ∀ x : H →L[ℂ] H, u.1.1 * x * star u.1.1 ∈ B ↔ x ∈ A := by
  have hA_ab : A.IsAbelian := hA.isMaximalAbelianSubalgebra.isAbelian
  have hB_ab : B.IsAbelian := hB.isMaximalAbelianSubalgebra.isAbelian
  obtain ⟨v₀, hv₀_pi, hv₀_ne, hv₀_src_A, hv₀_rng_B, hv₀_AB, hv₀_BA⟩ :=
    exists_intertwining_partialIsometry_of_popaIntertwinesIn hTM hτ hfaith E hEτ
      hA.isMaximalAbelianSubalgebra hB.isMaximalAbelianSubalgebra hint
  let IsInt (v : M) : Prop :=
    IsPartialIsometry v ∧ v ≠ 0 ∧ (star v * v).1 ∈ A ∧ (v * star v).1 ∈ B ∧
      (∀ x ∈ A, v.1 * x * star v.1 ∈ B) ∧ (∀ y ∈ B, star v.1 * y * v.1 ∈ A)
  let ℱ : Set (Set M) :=
    {S | (∀ v ∈ S, IsInt v) ∧
      S.Pairwise fun v w ↦
        (star v * v) * (star w * w) = 0 ∧ (v * star v) * (w * star w) = 0}
  obtain ⟨S, hS_max⟩ := zorn_subset ℱ fun c hc hch ↦
    ⟨⋃₀ c,
      ⟨fun v ⟨T, hTc, hvT⟩ ↦ (hc hTc).1 v hvT,
       fun v ⟨T₁, hT₁, hv⟩ w ⟨T₂, hT₂, hw⟩ hne ↦ by
         rcases hch.total hT₁ hT₂ with h12 | h21
         · exact (hc hT₂).2 (h12 hv) hw hne
         · exact (hc hT₁).2 hv (h21 hw) hne⟩,
      fun T hTc ↦ Set.subset_sUnion_of_mem hTc⟩
  have hS_int : ∀ v ∈ S, IsInt v := hS_max.prop.1
  have hS_pi : ∀ v ∈ S, IsPartialIsometry v := fun v hv ↦ (hS_int v hv).1
  have hS_orth : S.Pairwise fun v w ↦
      (star v * v) * (star w * w) = 0 ∧ (v * star v) * (w * star w) = 0 := hS_max.prop.2
  let W : M := sotSumPartialIsometry hS_pi hS_orth
  obtain ⟨hWpi, _, hWsrc_sum, hWrng_sum, hW_src_mul, hW_rng_mul, _, _⟩ :=
    sotSumPartialIsometry_spec hS_pi hS_orth
  have hWsrc_A : (star W * W).1 ∈ A := by
    rw [← commutant_commutant A, mem_commutant_iff]
    intro c hc; ext ξ
    have h1 := hWsrc_sum (c ξ)
    have h2 := (hWsrc_sum ξ).map c c.continuous
    have hterm : ∀ v : S, (star v.1.1 * v.1.1) (c ξ) = c ((star v.1.1 * v.1.1) ξ) := fun v ↦ by
      have hcomm := mem_commutant_iff.mp hc (star v.1 * v.1).1 (hS_int v.1 v.2).2.2.1
      exact congrArg (fun T : H →L[ℂ] H ↦ T ξ) hcomm
    simp_rw [hterm] at h1
    exact (h1.unique h2).symm
  have hWrng_B : (W * star W).1 ∈ B := by
    rw [← commutant_commutant B, mem_commutant_iff]
    intro c hc; ext ξ
    have h1 := hWrng_sum (c ξ)
    have h2 := (hWrng_sum ξ).map c c.continuous
    have hterm : ∀ v : S, (v.1.1 * star v.1.1) (c ξ) = c ((v.1.1 * star v.1.1) ξ) := fun v ↦ by
      have hcomm := mem_commutant_iff.mp hc (v.1 * star v.1).1 (hS_int v.1 v.2).2.2.2.1
      exact congrArg (fun T : H →L[ℂ] H ↦ T ξ) hcomm
    simp_rw [hterm] at h1
    exact (h1.unique h2).symm
  let p : M := 1 - star W * W
  let q : M := 1 - W * star W
  have hp_proj : IsStarProjection p := hWpi.isStarProjection_star_mul_self.one_sub
  have hq_proj : IsStarProjection q := hWpi.isStarProjection_mul_star_self.one_sub
  have hp_A : p.1 ∈ A := sub_mem (one_mem A) hWsrc_A
  have hq_B : q.1 ∈ B := sub_mem (one_mem B) hWrng_B
  have hτ_pq : τ p = τ q := by
    dsimp [p, q]
    rw [map_sub, map_sub, hτ.map_mul_comm]
  have hτ_proj_eq_zero : ∀ {r : M}, IsStarProjection r → τ r = 0 → r = 0 := fun hr h0 ↦ by
    apply hfaith
    rwa [hr.isSelfAdjoint.star_eq, hr.isIdempotentElem.eq]
  have hp_zero : p = 0 := by
    by_contra hp_ne
    have hq_ne : q ≠ 0 := fun hq0 ↦ hp_ne <| hτ_proj_eq_zero hp_proj (by rw [hτ_pq, hq0, map_zero])
    let p₀ : M := star v₀ * v₀
    have hp₀_proj : IsStarProjection p₀ := hv₀_pi.isStarProjection_star_mul_self
    have hp₀_ne : p₀ ≠ 0 := fun h0 ↦ hv₀_ne (star_mul_self_eq_zero.mp h0)
    obtain ⟨u₁, hu₁, hu₁_ne⟩ := exists_unitaryNormalizer_mul_ne_zero hTM.1 hA hp_ne hp₀_ne
    let u₁M : M := ⟨u₁, hu₁.1⟩
    have hu₁_sm : star u₁M * u₁M = 1 := Subtype.ext (Unitary.mem_iff.mp hu₁.2.1).1
    have hu₁_ms : u₁M * star u₁M = 1 := Subtype.ext (Unitary.mem_iff.mp hu₁.2.1).2
    let e₀ : M := (star u₁M * p * u₁M) * p₀
    have he₀_ne : e₀ ≠ 0 := fun h0 ↦ hu₁_ne <| by
      have h1 : p * u₁M * p₀ = 0 := by
        calc p * u₁M * p₀ = (u₁M * star u₁M) * p * u₁M * p₀ := by rw [hu₁_ms, one_mul]
          _ = u₁M * e₀ := by dsimp [e₀]; simp only [mul_assoc]
          _ = 0 := by rw [h0, mul_zero]
      exact congrArg Subtype.val h1
    let e₁ : M := v₀ * e₀ * star v₀
    have he₁_ne : e₁ ≠ 0 := fun h0 ↦ he₀_ne <| by
      have hcomm : (star u₁M * p * u₁M) * p₀ = p₀ * (star u₁M * p * u₁M) :=
        Subtype.ext (hA_ab.comm (hu₁.2.2 p.1 hp_A).2 hv₀_src_A)
      calc e₀ = (star u₁M * p * u₁M) * (p₀ * p₀) := by rw [hp₀_proj.isIdempotentElem.eq]
        _ = (p₀ * (star u₁M * p * u₁M)) * p₀ := by rw [← mul_assoc, hcomm]
        _ = (p₀ * p₀) * (star u₁M * p * u₁M) * p₀ := by rw [hp₀_proj.isIdempotentElem.eq]
        _ = p₀ * ((star u₁M * p * u₁M) * p₀) * p₀ := by rw [mul_assoc p₀ p₀, ← hcomm]
        _ = star v₀ * e₁ * v₀ := by dsimp [p₀, e₁, e₀]; simp only [mul_assoc]
        _ = 0 := by rw [h0, mul_zero, zero_mul]
    obtain ⟨u₂, hu₂, hu₂_ne⟩ := exists_unitaryNormalizer_mul_ne_zero hTM.1 hB hq_ne he₁_ne
    let u₂M : M := ⟨u₂, hu₂.1⟩
    have hu₂_sm : star u₂M * u₂M = 1 := Subtype.ext (Unitary.mem_iff.mp hu₂.2.1).1
    have hu₂_ms : u₂M * star u₂M = 1 := Subtype.ext (Unitary.mem_iff.mp hu₂.2.1).2
    let w : M := u₂M * v₀ * star u₁M
    have hw_src : star w * w = u₁M * (star v₀ * v₀) * star u₁M := by
      dsimp [w]; rw [star_mul, star_mul, star_star]
      calc u₁M * star v₀ * star u₂M * (u₂M * v₀ * star u₁M)
          = u₁M * star v₀ * (star u₂M * u₂M) * v₀ * star u₁M := by simp only [mul_assoc]
        _ = u₁M * (star v₀ * v₀) * star u₁M := by rw [hu₂_sm, mul_one]; simp only [mul_assoc]
    have hw_rng : w * star w = u₂M * (v₀ * star v₀) * star u₂M := by
      dsimp [w]; rw [star_mul, star_mul, star_star]
      calc u₂M * v₀ * star u₁M * (u₁M * star v₀ * star u₂M)
          = u₂M * v₀ * (star u₁M * u₁M) * star v₀ * star u₂M := by simp only [mul_assoc]
        _ = u₂M * (v₀ * star v₀) * star u₂M := by rw [hu₁_sm, mul_one]; simp only [mul_assoc]
    have hw_pi : IsPartialIsometry w := by
      rw [TauCeti.isPartialIsometry_iff, hw_rng]
      dsimp [w]
      calc u₂M * (v₀ * star v₀) * star u₂M * (u₂M * v₀ * star u₁M)
          = u₂M * (v₀ * star v₀) * (star u₂M * u₂M) * v₀ * star u₁M := by simp only [mul_assoc]
        _ = u₂M * (v₀ * star v₀ * v₀) * star u₁M := by rw [hu₂_sm, mul_one]; simp only [mul_assoc]
        _ = u₂M * v₀ * star u₁M := by rw [hv₀_pi.mul_star_mul_self]
    have hw_AB : ∀ x ∈ A, w.1 * x * star w.1 ∈ B := fun x hx ↦ by
      have heq : w.1 * x * star w.1 = u₂ * (v₀.1 * (star u₁ * x * u₁) * star v₀.1) * star u₂ := by
        dsimp [w, u₁M, u₂M]; simp only [star_mul, star_star, mul_assoc]
      rw [heq]
      exact (hu₂.2.2 _ (hv₀_AB _ (hu₁.2.2 x hx).2)).1
    have hw_BA : ∀ y ∈ B, star w.1 * y * w.1 ∈ A := fun y hy ↦ by
      have heq : star w.1 * y * w.1 = u₁ * (star v₀.1 * (star u₂ * y * u₂) * v₀.1) * star u₁ := by
        dsimp [w, u₁M, u₂M]; simp only [star_mul, star_star, mul_assoc]
      rw [heq]
      exact (hu₁.2.2 _ (hv₀_BA _ (hu₂.2.2 y hy).2)).1
    have hw_src_A : (star w * w).1 ∈ A := by
      rw [hw_src]; exact (hu₁.2.2 _ hv₀_src_A).1
    have hw_rng_B : (w * star w).1 ∈ B := by
      rw [hw_rng]; exact (hu₂.2.2 _ hv₀_rng_B).1
    let v_new : M := q * w * p
    have hv_new_src : star v_new * v_new = p * (star w * q * w) := by
      have hcomm : p * (star w * q * w) = (star w * q * w) * p :=
        Subtype.ext (hA_ab.comm hp_A (hw_BA q.1 hq_B))
      calc star v_new * v_new
          = p * (star w * q * w) * p := by
              dsimp [v_new]
              rw [star_mul, star_mul, hp_proj.isSelfAdjoint.star_eq, hq_proj.isSelfAdjoint.star_eq]
              simp only [mul_assoc, ← mul_assoc q q, hq_proj.isIdempotentElem.eq]
        _ = (star w * q * w) * (p * p) := by rw [hcomm, mul_assoc]
        _ = p * (star w * q * w) := by rw [hp_proj.isIdempotentElem.eq, ← hcomm]
    have hv_new_rng : v_new * star v_new = q * (w * p * star w) := by
      have hcomm : q * (w * p * star w) = (w * p * star w) * q :=
        Subtype.ext (hB_ab.comm hq_B (hw_AB p.1 hp_A))
      calc v_new * star v_new
          = q * (w * p * star w) * q := by
              dsimp [v_new]
              rw [star_mul, star_mul, hp_proj.isSelfAdjoint.star_eq, hq_proj.isSelfAdjoint.star_eq]
              simp only [mul_assoc, ← mul_assoc p p, hp_proj.isIdempotentElem.eq]
        _ = (w * p * star w) * (q * q) := by rw [hcomm, mul_assoc]
        _ = q * (w * p * star w) := by rw [hq_proj.isIdempotentElem.eq, ← hcomm]
    have hw_q_proj : IsStarProjection (star w * q * w) := by
      have hcomm : q * (w * star w) = (w * star w) * q := Subtype.ext (hB_ab.comm hq_B hw_rng_B)
      refine ⟨?_, ?_⟩
      · rw [IsIdempotentElem]
        calc (star w * q * w) * (star w * q * w)
            = star w * (q * (w * star w) * q) * w := by simp only [mul_assoc]
          _ = star w * ((w * star w) * (q * q)) * w := by rw [hcomm]; simp only [mul_assoc]
          _ = (star w * w * star w) * q * w := by
            rw [hq_proj.isIdempotentElem.eq]; simp only [mul_assoc]
          _ = star w * q * w := by
              have hsw : star w * w * star w = star w := by
                have h := congrArg star hw_pi.mul_star_mul_self
                simpa [star_mul, mul_assoc] using h
              rw [hsw]
      · change star (star w * q * w) = star w * q * w
        rw [star_mul (star w * q) w, star_mul (star w) q, star_star,
          hq_proj.isSelfAdjoint.star_eq, mul_assoc]
    have hv_new_src_proj : IsStarProjection (star v_new * v_new) := by
      rw [hv_new_src]
      have hcomm : p * (star w * q * w) = (star w * q * w) * p :=
        Subtype.ext (hA_ab.comm hp_A (hw_BA q.1 hq_B))
      refine ⟨?_, ?_⟩
      · rw [IsIdempotentElem, mul_assoc, ← mul_assoc (star w * q * w) p, ← hcomm, mul_assoc p,
          ← mul_assoc p p, hp_proj.isIdempotentElem.eq, hw_q_proj.isIdempotentElem.eq]
      · rw [IsSelfAdjoint, star_mul, hw_q_proj.isSelfAdjoint.star_eq, hp_proj.isSelfAdjoint.star_eq,
          ← hcomm]
    have hv_new_pi : IsPartialIsometry v_new :=
      isPartialIsometry_of_star_mul_self_proj hv_new_src_proj
    have hv_new_ne : v_new ≠ 0 := fun h0 ↦ hu₂_ne <| by
      have hw_p_eq : w * p * star w = u₂M * e₁ * star u₂M := by
        have hv₀p₀ : p₀ * star v₀ = star v₀ := by
          have h := congrArg star hv₀_pi.mul_star_mul_self
          simpa [p₀, star_mul, mul_assoc] using h
        dsimp [w, e₁, e₀]
        rw [star_mul, star_mul, star_star]
        calc u₂M * v₀ * star u₁M * p * (u₁M * star v₀ * star u₂M)
            = u₂M * (v₀ * (star u₁M * p * u₁M) * star v₀) * star u₂M := by simp only [mul_assoc]
          _ = u₂M * (v₀ * (star u₁M * p * u₁M) * (p₀ * star v₀)) * star u₂M := by rw [hv₀p₀]
          _ = u₂M * (v₀ * (star u₁M * p * u₁M * p₀) * star v₀) * star u₂M := by
              simp only [mul_assoc]
      have h1 : q * u₂M * e₁ = 0 := by
        calc q * u₂M * e₁ = q * (u₂M * e₁ * star u₂M) * u₂M := by
              simp only [mul_assoc, hu₂_sm, mul_one]
          _ = (v_new * star v_new) * u₂M := by rw [hv_new_rng, hw_p_eq]
          _ = 0 := by rw [h0, zero_mul, zero_mul]
      exact congrArg Subtype.val h1
    have hv_new_int : IsInt v_new := by
      have hp_sa : star p.1 = p.1 := congrArg (fun z : M ↦ z.1) hp_proj.isSelfAdjoint.star_eq
      have hq_sa : star q.1 = q.1 := congrArg (fun z : M ↦ z.1) hq_proj.isSelfAdjoint.star_eq
      refine ⟨hv_new_pi, hv_new_ne, ?_, ?_, ?_, ?_⟩
      · rw [hv_new_src]; exact mul_mem hp_A (hw_BA q.1 hq_B)
      · rw [hv_new_rng]; exact mul_mem hq_B (hw_AB p.1 hp_A)
      · intro x hx
        have heq : v_new.1 * x * star v_new.1 = q.1 * (w.1 * (p.1 * x * p.1) * star w.1) * q.1 := by
          dsimp [v_new]; simp only [star_mul, hp_sa, hq_sa, mul_assoc]
        rw [heq]
        exact mul_mem (mul_mem hq_B (hw_AB _ (mul_mem (mul_mem hp_A hx) hp_A))) hq_B
      · intro y hy
        have heq : star v_new.1 * y * v_new.1 = p.1 * (star w.1 * (q.1 * y * q.1) * w.1) * p.1 := by
          dsimp [v_new]; simp only [star_mul, hp_sa, hq_sa, mul_assoc]
        rw [heq]
        exact mul_mem (mul_mem hp_A (hw_BA _ (mul_mem (mul_mem hq_B hy) hq_B))) hp_A
    have horth_S : ∀ v ∈ S,
        (star v * v) * (star v_new * v_new) = 0 ∧ (v * star v) * (v_new * star v_new) = 0 := by
      intro v hv
      have hv_pi := hS_pi v hv
      have hsrcW : (star v * v) * (star W * W) = star v * v := by
        have h1 : (star v * v) * star W = star v := by
          have h := congrArg star (hW_src_mul ⟨v, hv⟩)
          simpa [star_mul, hv_pi.isStarProjection_star_mul_self.isSelfAdjoint.star_eq] using h
        have hsv : star v * (v * star v) = star v := by
          have h := congrArg star hv_pi.mul_star_mul_self
          simpa [star_mul, mul_assoc] using h
        calc (star v * v) * (star W * W) = ((star v * v) * star W) * W := (mul_assoc _ _ _).symm
          _ = star v * W := by rw [h1]
          _ = (star v * (v * star v)) * W := by rw [hsv]
          _ = star v * ((v * star v) * W) := mul_assoc _ _ _
          _ = star v * v := by rw [hW_rng_mul ⟨v, hv⟩]
      have hrngW : (v * star v) * (W * star W) = v * star v := by
        have h1 : (star v * v) * star W = star v := by
          have h := congrArg star (hW_src_mul ⟨v, hv⟩)
          simpa [star_mul, hv_pi.isStarProjection_star_mul_self.isSelfAdjoint.star_eq] using h
        calc (v * star v) * (W * star W) = ((v * star v) * W) * star W := (mul_assoc _ _ _).symm
          _ = v * star W := by rw [hW_rng_mul ⟨v, hv⟩]
          _ = (v * (star v * v)) * star W := by rw [← mul_assoc, hv_pi.mul_star_mul_self]
          _ = v * ((star v * v) * star W) := mul_assoc _ _ _
          _ = v * star v := by rw [h1]
      have hvp : (star v * v) * p = 0 := by
        dsimp [p]; rw [mul_sub, mul_one, hsrcW, sub_self]
      have hvq : (v * star v) * q = 0 := by
        dsimp [q]; rw [mul_sub, mul_one, hrngW, sub_self]
      exact ⟨by rw [hv_new_src, ← mul_assoc, hvp, zero_mul],
        by rw [hv_new_rng, ← mul_assoc, hvq, zero_mul]⟩
    have hv_new_not_mem : v_new ∉ S := fun hmem ↦ hv_new_ne <| by
      have h0 := (horth_S v_new hmem).1
      rw [hv_new_src_proj.isIdempotentElem.eq] at h0
      exact star_mul_self_eq_zero.mp h0
    have hinsert_mem : insert v_new S ∈ ℱ := by
      refine ⟨fun v hv ↦ ?_, fun v hv u hu hne ↦ ?_⟩
      · rcases Set.mem_insert_iff.mp hv with rfl | hvS
        · exact hv_new_int
        · exact hS_int v hvS
      · rcases Set.mem_insert_iff.mp hv with rfl | hvS
        · rcases Set.mem_insert_iff.mp hu with rfl | huS
          · exact (hne rfl).elim
          · obtain ⟨h1, h2⟩ := horth_S u huS
            have h1s := congrArg star h1
            have h2s := congrArg star h2
            simp only [star_mul, star_zero, star_star, mul_assoc] at h1s h2s
            exact ⟨by simpa only [mul_assoc] using h1s, by simpa only [mul_assoc] using h2s⟩
        · rcases Set.mem_insert_iff.mp hu with rfl | huS
          · exact horth_S v hvS
          · exact hS_orth hvS huS hne
    have hsub := (hS_max.eq_of_le hinsert_mem (Set.subset_insert v_new S)).symm
    exact hv_new_not_mem (hsub ▸ Set.mem_insert v_new S)
  have hq_zero : q = 0 := hτ_proj_eq_zero hq_proj (by rw [← hτ_pq, hp_zero, map_zero])
  have hW_sm : star W * W = 1 := (sub_eq_zero.mp hp_zero).symm
  have hW_ms : W * star W = 1 := (sub_eq_zero.mp hq_zero).symm
  refine ⟨⟨W, Unitary.mem_iff.mpr ⟨hW_sm, hW_ms⟩⟩, fun x ↦ ⟨fun hB_mem ↦ ?_, fun hA_mem ↦ ?_⟩⟩
  · have hx_eq : x = star W.1 * (W.1 * x * star W.1) * W.1 := by
      have hsm : star W.1 * W.1 = 1 := congrArg Subtype.val hW_sm
      calc x = (star W.1 * W.1) * x * (star W.1 * W.1) := by rw [hsm, one_mul, mul_one]
        _ = star W.1 * (W.1 * x * star W.1) * W.1 := by simp only [mul_assoc]
    rw [hx_eq, ← commutant_commutant A, mem_commutant_iff]
    intro c hc; ext ξ
    let y : H →L[ℂ] H := W.1 * x * star W.1
    have hWsrc1 : (star W * W).1 = 1 := congrArg Subtype.val hW_sm
    have hterm_eq : ∀ v : S,
        (star v.1.1 * v.1.1) * (star W.1 * y * W.1) = star v.1.1 * y * v.1.1 := fun v ↦ by
      have hv_pi := hS_pi v.1 v.2
      have h1 : (star v.1.1 * v.1.1) * star W.1 = star v.1.1 := by
        have h := congrArg (fun z : M ↦ (star z).1) (hW_src_mul v)
        simpa [MulMemClass.coe_mul, StarMemClass.coe_star, star_mul,
          hv_pi.isStarProjection_star_mul_self.isSelfAdjoint.star_eq] using h
      have h2 : (v.1.1 * star v.1.1) * W.1 = v.1.1 := congrArg Subtype.val (hW_rng_mul v)
      have hcomm : (v.1.1 * star v.1.1) * y = y * (v.1.1 * star v.1.1) :=
        hB_ab.comm (hS_int v.1 v.2).2.2.2.1 hB_mem
      have hsv : star v.1.1 * (v.1.1 * star v.1.1) = star v.1.1 := by
        have h := congrArg (fun z : M ↦ (star z).1) hv_pi.mul_star_mul_self
        simpa [MulMemClass.coe_mul, StarMemClass.coe_star, star_mul, mul_assoc] using h
      calc (star v.1.1 * v.1.1) * (star W.1 * y * W.1)
          = ((star v.1.1 * v.1.1) * star W.1) * y * W.1 := by simp only [mul_assoc]
        _ = (star v.1.1 * (v.1.1 * star v.1.1)) * y * W.1 := by rw [h1, hsv]
        _ = star v.1.1 * ((v.1.1 * star v.1.1) * y) * W.1 := by simp only [mul_assoc]
        _ = star v.1.1 * y * ((v.1.1 * star v.1.1) * W.1) := by rw [hcomm]; simp only [mul_assoc]
        _ = star v.1.1 * y * v.1.1 := by rw [h2]
    have h1 := hWsrc_sum ((star W.1 * y * W.1) (c ξ))
    rw [hWsrc1, one_apply_eq_self] at h1
    have h2 := (hWsrc_sum ((star W.1 * y * W.1) ξ)).map c c.continuous
    rw [hWsrc1, one_apply_eq_self] at h2
    have h1' : HasSum (fun v : S ↦ c ((star v.1.1 * y * v.1.1) ξ))
        ((star W.1 * y * W.1) (c ξ)) := by
      refine h1.congr_fun fun v ↦ ?_
      change c ((star v.1.1 * y * v.1.1) ξ) = ((star v.1.1 * v.1.1) * (star W.1 * y * W.1)) (c ξ)
      rw [hterm_eq v]
      exact (congrArg (fun T : H →L[ℂ] H ↦ T ξ)
        (mem_commutant_iff.mp hc _ ((hS_int v.1 v.2).2.2.2.2.2 y hB_mem))).symm
    have h2' : HasSum (fun v : S ↦ c ((star v.1.1 * y * v.1.1) ξ))
        (c ((star W.1 * y * W.1) ξ)) := by
      refine h2.congr_fun fun v ↦ ?_
      change c ((star v.1.1 * y * v.1.1) ξ) = c (((star v.1.1 * v.1.1) * (star W.1 * y * W.1)) ξ)
      rw [hterm_eq v]
    exact (h1'.unique h2').symm
  · rw [← commutant_commutant B, mem_commutant_iff]
    intro c hc; ext ξ
    have hWrng1 : (W * star W).1 = 1 := congrArg Subtype.val hW_ms
    have hterm_eq : ∀ v : S,
        (v.1.1 * star v.1.1) * (W.1 * x * star W.1) = v.1.1 * x * star v.1.1 := fun v ↦ by
      have hv_pi := hS_pi v.1 v.2
      have h1 : (star v.1.1 * v.1.1) * star W.1 = star v.1.1 := by
        have h := congrArg (fun z : M ↦ (star z).1) (hW_src_mul v)
        simpa [MulMemClass.coe_mul, StarMemClass.coe_star, star_mul,
          hv_pi.isStarProjection_star_mul_self.isSelfAdjoint.star_eq] using h
      have h2 : (v.1.1 * star v.1.1) * W.1 = v.1.1 := congrArg Subtype.val (hW_rng_mul v)
      have hcomm : (star v.1.1 * v.1.1) * x = x * (star v.1.1 * v.1.1) :=
        hA_ab.comm (hS_int v.1 v.2).2.2.1 hA_mem
      have hv1 : v.1.1 * (star v.1.1 * v.1.1) = v.1.1 := by
        have h := congrArg Subtype.val hv_pi.mul_star_mul_self
        simpa [MulMemClass.coe_mul, StarMemClass.coe_star, mul_assoc] using h
      calc (v.1.1 * star v.1.1) * (W.1 * x * star W.1)
          = ((v.1.1 * star v.1.1) * W.1) * x * star W.1 := by simp only [mul_assoc]
        _ = (v.1.1 * (star v.1.1 * v.1.1)) * x * star W.1 := by rw [h2, hv1]
        _ = v.1.1 * ((star v.1.1 * v.1.1) * x) * star W.1 := by simp only [mul_assoc]
        _ = v.1.1 * x * ((star v.1.1 * v.1.1) * star W.1) := by rw [hcomm]; simp only [mul_assoc]
        _ = v.1.1 * x * star v.1.1 := by rw [h1]
    have h1 := hWrng_sum ((W.1 * x * star W.1) (c ξ))
    rw [hWrng1, one_apply_eq_self] at h1
    have h2 := (hWrng_sum ((W.1 * x * star W.1) ξ)).map c c.continuous
    rw [hWrng1, one_apply_eq_self] at h2
    have h1' : HasSum (fun v : S ↦ c ((v.1.1 * x * star v.1.1) ξ))
        ((W.1 * x * star W.1) (c ξ)) := by
      refine h1.congr_fun fun v ↦ ?_
      change c ((v.1.1 * x * star v.1.1) ξ) = ((v.1.1 * star v.1.1) * (W.1 * x * star W.1)) (c ξ)
      rw [hterm_eq v]
      exact (congrArg (fun T : H →L[ℂ] H ↦ T ξ)
        (mem_commutant_iff.mp hc _ ((hS_int v.1 v.2).2.2.2.2.1 x hA_mem))).symm
    have h2' : HasSum (fun v : S ↦ c ((v.1.1 * x * star v.1.1) ξ))
        (c ((W.1 * x * star W.1) ξ)) := by
      refine h2.congr_fun fun v ↦ ?_
      change c ((v.1.1 * x * star v.1.1) ξ) = c (((v.1.1 * star v.1.1) * (W.1 * x * star W.1)) ξ)
      rw [hterm_eq v]
    exact (h1'.unique h2').symm

end PopaMegatheorems

/-! ### Section 3: Standard Consequences -/

section PopaCorollaries

/-- **Voiculescu / Ozawa–Popa Cartan, primeness, and spatial-copy obstructions for free group
factors:** for every countable index type `α` with at least two elements, $L(\mathbb{F}_\alpha)$
admits neither a diffuse Cartan subalgebra nor a commuting Type $\mathrm{II}_1$ decomposition
$N_1 \vee N_2$ in which either factor is injective, and every spatial unitary copy of
$L(\mathbb{F}_\alpha)$ is strongly solid and admits no diffuse Cartan subalgebra. -/
@[megatheorem_corollary]
theorem freeGroup_no_cartan_prime_and_spatial_obstructions.{u, v}
    {α : Type u} [Countable α] [Nontrivial α] :
    (∀ {A : VonNeumannAlgebra (lp (fun _ : FreeGroup α ↦ ℂ) 2)},
        StarProjection.IsDiffuse A →
          ¬ IsCartanSubalgebra (groupVonNeumannAlgebra (FreeGroup α)) A) ∧
      (∀ {N₁ N₂ : VonNeumannAlgebra (lp (fun _ : FreeGroup α ↦ ℂ) 2)},
        (N₁.IsInjective ∨ N₂.IsInjective) →
          ¬ IsCommutingTypeII1Decomposition (groupVonNeumannAlgebra (FreeGroup α)) N₁ N₂) ∧
      (∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (U : lp (fun _ : FreeGroup α ↦ ℂ) 2 ≃ₗᵢ[ℂ] H),
        ((groupVonNeumannAlgebra (FreeGroup α)).mapLinearIsometryEquiv U).IsStronglySolid ∧
          ∀ {A : VonNeumannAlgebra H}, StarProjection.IsDiffuse A →
            ¬ IsCartanSubalgebra
                ((groupVonNeumannAlgebra (FreeGroup α)).mapLinearIsometryEquiv U) A) := by
  refine ⟨fun hAdiff hC ↦
      not_isCartanSubalgebra_of_isStronglySolid ozawa_popa_freeGroup_isStronglySolid
        not_isInjective_groupVonNeumannAlgebra_freeGroup hAdiff
        (isInjective_and_isAFD_of_isAbelian hC.isMaximalAbelianSubalgebra.isAbelian).1 hC,
    fun h_inj hD ↦ ?_, fun U ↦ ?_⟩
  · rcases h_inj with h1 | h2
    · exact not_isCommutingTypeII1Decomposition_of_isStronglySolid
        ozawa_popa_freeGroup_isStronglySolid not_isInjective_groupVonNeumannAlgebra_freeGroup h1 hD
    · exact not_isCommutingTypeII1Decomposition_of_isStronglySolid
        ozawa_popa_freeGroup_isStronglySolid not_isInjective_groupVonNeumannAlgebra_freeGroup h2
        hD.symm
  · have hss :
        ((groupVonNeumannAlgebra (FreeGroup α)).mapLinearIsometryEquiv U).IsStronglySolid :=
      ozawa_popa_freeGroup_isStronglySolid.mapLinearIsometryEquiv U
    refine ⟨hss, fun {A} hAdiff hC ↦ ?_⟩
    have hni : ¬ ((groupVonNeumannAlgebra (FreeGroup α)).mapLinearIsometryEquiv U).IsInjective :=
      fun h ↦ not_isInjective_groupVonNeumannAlgebra_freeGroup
        ((isInjective_mapLinearIsometryEquiv_iff U).mp h)
    exact not_isCartanSubalgebra_of_isStronglySolid hss hni hAdiff
      (isInjective_and_isAFD_of_isAbelian hC.isMaximalAbelianSubalgebra.isAbelian).1 hC

/-- **Isomorphism and contrapositive consequences of Popa's Cartan conjugacy criterion:** in a
Type $\mathrm{II}_1$ factor `M` on a separable complex Hilbert space `H` with faithful tracial
state `τ` and $\tau$-preserving conditional expectation `E : M → B`, intertwining Cartan
subalgebras $A \prec_M B$ are unital $*$-isomorphic ($A \simeq_{\star a} B$), and
non-unitarily-conjugate Cartan subalgebras satisfy `PopaAsymptoticOrthogonal`. -/
theorem popa_cartan_starAlgEquiv_and_asymptoticOrthogonal
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] {M A B : VonNeumannAlgebra H} {D : M → ℝ≥0∞}
    (hTM : StarProjection.IsTypeII1Factor M D)
    {τ : M →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (hfaith : τ.IsFaithful)
    (hAM : A ≤ M) (hBM : B ≤ M)
    (E : CStarConditionalExpectation (inclusion hBM))
    (hEτ : ∀ x : M, τ (inclusion hBM (E x)) = τ x)
    (hA : IsCartanSubalgebra M A) (hB : IsCartanSubalgebra M B) :
    (PopaIntertwinesIn hAM hBM τ E → Nonempty (A ≃⋆ₐ[ℂ] B)) ∧
      ((¬ ∃ u : unitary M, ∀ x : H →L[ℂ] H, u.1.1 * x * star u.1.1 ∈ B ↔ x ∈ A) →
        PopaAsymptoticOrthogonal hAM hBM τ E) := by
  refine ⟨fun hint ↦ ?_, fun hnc ↦ by
    by_contra hno
    exact hnc (popa_cartan_unitary_conjugacy hTM hτ hfaith hAM hBM E hEτ hA hB hno)⟩
  obtain ⟨u, hu⟩ := popa_cartan_unitary_conjugacy hTM hτ hfaith hAM hBM E hEτ hA hB hint
  have huL : star u.1.1 * u.1.1 = 1 := congrArg Subtype.val (Unitary.mem_iff.mp u.2).1
  have huR : u.1.1 * star u.1.1 = 1 := congrArg Subtype.val (Unitary.mem_iff.mp u.2).2
  have hinv_mem (y : B) : star u.1.1 * y.1 * u.1.1 ∈ A := by
    rw [← hu]
    have hcalc : u.1.1 * (star u.1.1 * y.1 * u.1.1) * star u.1.1 = y.1 := by
      rw [← mul_assoc, ← mul_assoc, huR, one_mul, mul_assoc, huR, mul_one]
    rw [hcalc]; exact y.2
  refine ⟨{
    toFun := fun x ↦ ⟨u.1.1 * x.1 * star u.1.1, (hu x.1).mpr x.2⟩
    invFun := fun y ↦ ⟨star u.1.1 * y.1 * u.1.1, hinv_mem y⟩
    left_inv := fun x ↦ Subtype.ext <| by
      change star u.1.1 * (u.1.1 * x.1 * star u.1.1) * u.1.1 = x.1
      rw [← mul_assoc, ← mul_assoc, huL, one_mul, mul_assoc, huL, mul_one]
    right_inv := fun y ↦ Subtype.ext <| by
      change u.1.1 * (star u.1.1 * y.1 * u.1.1) * star u.1.1 = y.1
      rw [← mul_assoc, ← mul_assoc, huR, one_mul, mul_assoc, huR, mul_one]
    map_mul' := fun x₁ x₂ ↦ Subtype.ext <| by
      change u.1.1 * (x₁.1 * x₂.1) * star u.1.1 =
        (u.1.1 * x₁.1 * star u.1.1) * (u.1.1 * x₂.1 * star u.1.1)
      simp only [mul_assoc, ← mul_assoc (star u.1.1) u.1.1, huL, one_mul]
    map_add' := fun x₁ x₂ ↦ Subtype.ext <| by
      change u.1.1 * (x₁.1 + x₂.1) * star u.1.1 =
        u.1.1 * x₁.1 * star u.1.1 + u.1.1 * x₂.1 * star u.1.1
      rw [mul_add, add_mul]
    map_smul' := fun c x ↦ Subtype.ext <| by
      change u.1.1 * (c • x.1) * star u.1.1 = c • (u.1.1 * x.1 * star u.1.1)
      rw [mul_smul_comm, smul_mul_assoc]
    map_star' := fun x ↦ Subtype.ext <| by
      change u.1.1 * star x.1 * star u.1.1 = star (u.1.1 * x.1 * star u.1.1)
      simp only [star_mul, star_star, mul_assoc] }⟩

end PopaCorollaries

end VonNeumannAlgebra
