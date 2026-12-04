module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.ChainClosureField
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.EllipticNonTorsion
public import PaperLib.AlgebraicGeometry.ModuliCurveK3.LowGenusPetri

/-!
# Gieseker--Petri Over the Algebraic Closure of Laurent Series

This file lifts Gieseker--Petri injectivity from the twisted elliptic-chain function fields
`twistedChainField e u₀ g / K⸨T⸩` (proved in `ChainSlopeSpec.lean`) to the base change
`F_Ω := Ω ⊗[L] F₁` over the algebraically closed field `Ω := AlgebraicClosure (LaurentSeries K)`.

## Main results

* `AlgebraicGeometry.exists_giesekerPetri_algClosed_over`: for every algebraically closed field
  `k : Type u` and every `g ≥ 1`, there exist an algebraically closed extension `Ω / k` in the
  same universe `Type u` and a genus-`g` function field `F / Ω` satisfying Gieseker--Petri for
  every canonical divisor `K` and every divisor `D`.
-/

@[expose] public section

universe u

open TauCeti TauCeti.AlgebraicGeometry
open scoped TensorProduct IntermediateField

namespace AlgebraicGeometry

section ChainPetriClosure

/-- Helper: Gieseker--Petri injectivity descends from `F_Ω := Ω ⊗[L] F₁` to some finite
subextension `M / L`, where it embeds into a twisted chain field `F' / L` that satisfies
Gieseker--Petri. -/
private theorem petri_injective_tensor_of_finite_descent {L Ω F₁ : Type u}
    [Field L] [Field Ω] [Algebra L Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω]
    [Field F₁] [Algebra L F₁] (hF₁ : IsFunctionField L F₁) (hex₁ : IsIntegrallyClosedIn L F₁)
    {g : ℕ} (hg1 : 1 ≤ g) (hg₁ : genus L F₁ = g)
    (hField : IsField (Ω ⊗[L] F₁))
    (hF_Ω : let _ : Field (Ω ⊗[L] F₁) := hField.toField; IsFunctionField Ω (Ω ⊗[L] F₁))
    (hg_Ω : let _ : Field (Ω ⊗[L] F₁) := hField.toField; genus Ω (Ω ⊗[L] F₁) = g)
    {x₁ : F₁} (hx₁_tr : ¬ IsAlgebraic L x₁)
    (hdeg_poles_Ω : let _ : Field (Ω ⊗[L] F₁) := hField.toField
      let x_Ω : Ω ⊗[L] F₁ := (1 : Ω) ⊗ₜ[L] x₁
      (Divisor.poles hF_Ω (Units.mk0 x_Ω (by
        have hx₁_ne : x₁ ≠ 0 := fun h0 ↦ hx₁_tr (h0 ▸ isAlgebraic_zero)
        exact (map_ne_zero (Algebra.TensorProduct.includeRight (R := L) (A := Ω) (B := F₁))).mpr
          hx₁_ne))).degree =
        (Divisor.poles hF₁ (Units.mk0 x₁ fun h0 ↦ hx₁_tr (h0 ▸ isAlgebraic_zero))).degree)
    (K₁ : Divisor L F₁) (hK₁ : K₁.IsRiemannRochDivisor g) (hK₁0 : 0 ≤ K₁)
    (hK₁fin : ∀ P ∈ K₁.support, x₁ ∈ P.integers)
    (hdesc : ∀ (M : IntermediateField L Ω) [FiniteDimensional L M],
      ∃ (F' : Type u) (_ : Field F') (_ : Algebra L F')
        (hF' : IsFunctionField L F') (_ : IsIntegrallyClosedIn L F')
        (φ : L →+* L) (ψ : M →+* L) (ι' : F₁ →+* F') (Φ : M ⊗[L] F₁ →+* F'),
        genus L F' = g ∧
        (∀ c : L, ι' (algebraMap L F₁ c) = algebraMap L F' (φ c)) ∧
        (∀ c : M, Φ (c ⊗ₜ[L] (1 : F₁)) = algebraMap L F' (ψ c)) ∧
        (∀ a : F₁, Φ ((1 : M) ⊗ₜ[L] a) = ι' a) ∧
        (Divisor.poles hF' (Units.mk0 (ι' x₁) ((map_ne_zero ι').mpr
          fun h0 ↦ hx₁_tr (h0 ▸ isAlgebraic_zero)))).degree =
          (Divisor.poles hF₁ (Units.mk0 x₁ fun h0 ↦ hx₁_tr (h0 ▸ isAlgebraic_zero))).degree ∧
        (∀ {k : ℕ} {v : Fin k → M ⊗[L] F₁},
          LinearIndependent M v → LinearIndependent L (fun r ↦ Φ (v r))) ∧
        (∀ (K' : Divisor L F'), K'.IsRiemannRochDivisor g →
          ∀ (D' : Divisor L F'), Function.Injective (Divisor.petriMap D' K'))) :
    let _ : Field (Ω ⊗[L] F₁) := hField.toField
    ∀ (K : Divisor Ω (Ω ⊗[L] F₁)), K.IsRiemannRochDivisor g →
      ∀ (D : Divisor Ω (Ω ⊗[L] F₁)), Function.Injective (Divisor.petriMap D K) := by
  classical
  let _ : Field (Ω ⊗[L] F₁) := hField.toField
  let ι_Ω : F₁ →+* (Ω ⊗[L] F₁) := Algebra.TensorProduct.includeRight.toRingHom
  have hι_Ω_alg : ∀ c : L, ι_Ω (algebraMap L F₁ c) = algebraMap Ω (Ω ⊗[L] F₁) (algebraMap L Ω c) :=
    fun c ↦ by
      change (1 : Ω) ⊗ₜ[L] (algebraMap L F₁ c) = (algebraMap L Ω c) ⊗ₜ[L] (1 : F₁)
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have hι_Ω_disj : ∀ {n : ℕ} {b : Fin n → F₁}, LinearIndependent L b →
      LinearIndependent Ω (fun j ↦ ι_Ω (b j)) := fun hli ↦
    tensor_includeRight_linearDisjoint (Ω := Ω) hli
  have hex_Ω : IsIntegrallyClosedIn Ω (Ω ⊗[L] F₁) := isIntegrallyClosedIn_of_isAlgClosed
  obtain ⟨K_Ω, hK_Ω, hK_Ω_mem⟩ := exists_canonical_baseChange hF₁ hex₁ hF_Ω hex_Ω hg₁ hg_Ω hg1
    (algebraMap L Ω) ι_Ω hι_Ω_alg hι_Ω_disj hx₁_tr hdeg_poles_Ω hK₁ hK₁0 hK₁fin
  have _ : FiniteDimensional L ↥(riemannRochSpace K₁) := finiteDimensional_riemannRochSpace hF₁ K₁
  have _ : FiniteDimensional Ω ↥(riemannRochSpace K_Ω) :=
    finiteDimensional_riemannRochSpace hF_Ω K_Ω
  have hdimK₁ : Module.finrank L ↥(riemannRochSpace K₁) = g := by
    have hK₁g : K₁.IsRiemannRochDivisor (genus L F₁) := hg₁.symm ▸ hK₁
    rw [← Divisor.dim_def, hK₁g.dim_eq hF₁ hex₁, hg₁]
  have hdimKΩ : Module.finrank Ω ↥(riemannRochSpace K_Ω) = g := by
    have hKΩg : K_Ω.IsRiemannRochDivisor (genus Ω (Ω ⊗[L] F₁)) := hg_Ω.symm ▸ hK_Ω
    rw [← Divisor.dim_def, hKΩg.dim_eq hF_Ω hex_Ω, hg_Ω]
  let bK₁ : Module.Basis (Fin g) L ↥(riemannRochSpace K₁) :=
    (Module.finBasis L ↥(riemannRochSpace K₁)).reindex (finCongr hdimK₁)
  have hli_ωΩ : LinearIndependent Ω (fun a : Fin g ↦
      (⟨ι_Ω (bK₁ a).1, hK_Ω_mem (bK₁ a).1 (bK₁ a).2⟩ : riemannRochSpace K_Ω)) := by
    have h := hι_Ω_disj (bK₁.linearIndependent.map' (riemannRochSpace K₁).subtype
      (Submodule.ker_subtype _))
    exact h.of_comp (riemannRochSpace K_Ω).subtype
  have _ : Nonempty (Fin g) := ⟨⟨0, by omega⟩⟩
  let bKΩ : Module.Basis (Fin g) Ω ↥(riemannRochSpace K_Ω) :=
    basisOfLinearIndependentOfCardEqFinrank hli_ωΩ (by rw [Fintype.card_fin, hdimKΩ])
  have hbKΩ_apply : ∀ a : Fin g, (bKΩ a : Ω ⊗[L] F₁) = ι_Ω (bK₁ a).1 := fun a ↦ by
    change ((basisOfLinearIndependentOfCardEqFinrank hli_ωΩ _ a :
      riemannRochSpace K_Ω) : Ω ⊗[L] F₁) = _
    simp
  have hpetri_KΩ : ∀ D : Divisor Ω (Ω ⊗[L] F₁), Function.Injective (Divisor.petriMap D K_Ω) := by
    by_contra hnot
    push Not at hnot
    obtain ⟨r, hr2, hrg, ξ, η, hξ_li, hη_li, h0eq, hsum0, hprod⟩ :=
      (exists_not_injective_petriMap_iff hF_Ω hex_Ω hK_Ω).mp hnot
    choose ζ hζ using hprod
    let A : Fin r → Fin g → Ω := fun i a ↦ bKΩ.repr (ξ i) a
    let B : Fin r → Fin g → Ω := fun j a ↦ bKΩ.repr (η j) a
    let C : Fin r → Fin r → Fin g → Ω := fun i j a ↦ bKΩ.repr (ζ i j) a
    let S_coeff : Finset Ω :=
      (Finset.univ.biUnion fun i : Fin r ↦ Finset.univ.image (A i)) ∪
      (Finset.univ.biUnion fun j : Fin r ↦ Finset.univ.image (B j)) ∪
      (Finset.univ.biUnion fun i : Fin r ↦ Finset.univ.biUnion fun j : Fin r ↦
        Finset.univ.image (C i j))
    let M : IntermediateField L Ω := IntermediateField.adjoin L (S_coeff : Set Ω)
    have _ : FiniteDimensional L M :=
      IntermediateField.finiteDimensional_adjoin fun w _ ↦
        Algebra.IsIntegral.isIntegral (R := L) w
    obtain ⟨F', _, _, hF', hex', φ, ψ, ι', Φ, hg', hι'alg, hΦm, hΦa, hdeg', hΦdisj, hpetri'⟩ :=
      hdesc M
    have hAM : ∀ i a, A i a ∈ M := fun i a ↦
      IntermediateField.subset_adjoin L _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)))
    have hBM : ∀ j a, B j a ∈ M := fun j a ↦
      IntermediateField.subset_adjoin L _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
          Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩)))
    have hCM : ∀ i j a, C i j a ∈ M := fun i j a ↦
      IntermediateField.subset_adjoin L _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
            Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩⟩))
    have hι'_disj : ∀ {n : ℕ} {b : Fin n → F₁}, LinearIndependent L b →
        LinearIndependent L (fun j ↦ ι' (b j)) := by
      intro n b hli
      have hliM : LinearIndependent M (fun j : Fin n ↦ (1 : M) ⊗ₜ[L] b j) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hmap := congrArg (Algebra.TensorProduct.map M.val (AlgHom.id L F₁)) hc
        rw [map_sum, map_zero] at hmap
        have hΩ : ∑ j : Fin n, (c j : Ω) • ι_Ω (b j) = 0 := by
          refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hmap
          rw [tensorMap_smul]; rfl
        intro j
        exact Subtype.ext (Fintype.linearIndependent_iff.mp (hι_Ω_disj hli) _ hΩ j)
      simpa only [hΦa] using hΦdisj hliM
    obtain ⟨K', hK', hK'_mem⟩ := exists_canonical_baseChange hF₁ hex₁ hF' hex' hg₁ hg' hg1
      φ ι' hι'alg hι'_disj hx₁_tr hdeg' hK₁ hK₁0 hK₁fin
    let liftSec : ∀ (s : riemannRochSpace K_Ω), (∀ a : Fin g, bKΩ.repr s a ∈ M) → M ⊗[L] F₁ :=
      fun s hs ↦ ∑ a : Fin g, ⟨bKΩ.repr s a, hs a⟩ ⊗ₜ[L] (bK₁ a).1
    have hlift_map : ∀ (s : riemannRochSpace K_Ω) (hs : ∀ a, bKΩ.repr s a ∈ M),
        Algebra.TensorProduct.map M.val (AlgHom.id L F₁) (liftSec s hs) = (s : Ω ⊗[L] F₁) := by
      intro s hs
      dsimp only [liftSec]
      rw [map_sum]
      calc ∑ a : Fin g, (bKΩ.repr s a) ⊗ₜ[L] (bK₁ a).1
          = ∑ a : Fin g, (bKΩ.repr s a) • (bKΩ a : Ω ⊗[L] F₁) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [hbKΩ_apply a]
            change (bKΩ.repr s a) ⊗ₜ[L] (bK₁ a).1 = ((bKΩ.repr s a) • (1 : Ω)) ⊗ₜ[L] (bK₁ a).1
            rw [smul_eq_mul, mul_one]
        _ = (s : Ω ⊗[L] F₁) := by
            have h := congrArg (riemannRochSpace K_Ω).subtype (bKΩ.sum_repr s)
            rw [map_sum] at h; exact h
    let ξM : Fin r → M ⊗[L] F₁ := fun i ↦ liftSec (ξ i) (hAM i)
    let ηM : Fin r → M ⊗[L] F₁ := fun j ↦ liftSec (η j) (hBM j)
    let ζM : Fin r → Fin r → M ⊗[L] F₁ := fun i j ↦ liftSec (ζ i j) (hCM i j)
    have hξM_map : ∀ i,
        Algebra.TensorProduct.map M.val (AlgHom.id L F₁) (ξM i) = (ξ i : Ω ⊗[L] F₁) :=
      fun i ↦ hlift_map (ξ i) (hAM i)
    have hηM_map : ∀ j,
        Algebra.TensorProduct.map M.val (AlgHom.id L F₁) (ηM j) = (η j : Ω ⊗[L] F₁) :=
      fun j ↦ hlift_map (η j) (hBM j)
    have hζM_map : ∀ i j,
        Algebra.TensorProduct.map M.val (AlgHom.id L F₁) (ζM i j) = (ζ i j : Ω ⊗[L] F₁) :=
      fun i j ↦ hlift_map (ζ i j) (hCM i j)
    have hinjM : Function.Injective (Algebra.TensorProduct.map M.val (AlgHom.id L F₁)) :=
      tensorMap_injective_of_injective M.val Subtype.val_injective
    have hli_lift : ∀ {v : Fin r → riemannRochSpace K_Ω} {vM : Fin r → M ⊗[L] F₁},
        LinearIndependent Ω v →
        (∀ i, Algebra.TensorProduct.map M.val (AlgHom.id L F₁) (vM i) = (v i : Ω ⊗[L] F₁)) →
        LinearIndependent M vM := by
      intro v vM hv hvM
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hmap := congrArg (Algebra.TensorProduct.map M.val (AlgHom.id L F₁)) hc
      rw [map_sum, map_zero] at hmap
      have hΩ : ∑ i : Fin r, (c i : Ω) • (v i : Ω ⊗[L] F₁) = 0 := by
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hmap
        rw [← hvM i, tensorMap_smul]
      have hli := hv.map' (riemannRochSpace K_Ω).subtype (Submodule.ker_subtype _)
      intro i
      exact Subtype.ext (Fintype.linearIndependent_iff.mp hli _ hΩ i)
    have hΦ_K' : ∀ (s : riemannRochSpace K_Ω) (hs : ∀ a, bKΩ.repr s a ∈ M),
        Φ (liftSec s hs) ∈ riemannRochSpace K' := fun s hs ↦ by
      dsimp only [liftSec]
      rw [map_sum]
      refine Submodule.sum_mem _ fun a _ ↦ ?_
      have htmul : Φ (⟨bKΩ.repr s a, hs a⟩ ⊗ₜ[L] (bK₁ a).1) =
          ψ ⟨bKΩ.repr s a, hs a⟩ • ι' (bK₁ a).1 := by
        have h : (⟨bKΩ.repr s a, hs a⟩ : M) ⊗ₜ[L] (bK₁ a).1 =
            ((⟨bKΩ.repr s a, hs a⟩ : M) ⊗ₜ[L] (1 : F₁)) * ((1 : M) ⊗ₜ[L] (bK₁ a).1) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
        rw [h, map_mul, hΦm, hΦa, Algebra.smul_def]
      rw [htmul]
      exact Submodule.smul_mem _ _ (hK'_mem (bK₁ a).1 (bK₁ a).2)
    let ξ' : Fin r → riemannRochSpace K' := fun i ↦ ⟨Φ (ξM i), hΦ_K' (ξ i) (hAM i)⟩
    let η' : Fin r → riemannRochSpace K' := fun j ↦ ⟨Φ (ηM j), hΦ_K' (η j) (hBM j)⟩
    let ζ' : Fin r → Fin r → riemannRochSpace K' :=
      fun i j ↦ ⟨Φ (ζM i j), hΦ_K' (ζ i j) (hCM i j)⟩
    have hnot' : ∃ D' : Divisor L F', ¬ Function.Injective (Divisor.petriMap D' K') := by
      rw [exists_not_injective_petriMap_iff hF' hex' hK']
      refine ⟨r, hr2, hrg, ξ', η',
        (hΦdisj (hli_lift hξ_li hξM_map)).of_comp (riemannRochSpace K').subtype,
        (hΦdisj (hli_lift hη_li hηM_map)).of_comp (riemannRochSpace K').subtype, ?_, ?_, ?_⟩
      · apply Subtype.ext
        change Φ (ξM ⟨0, by omega⟩) = Φ (ηM ⟨0, by omega⟩)
        congr 1; apply hinjM; rw [hξM_map, hηM_map, h0eq]
      · change ∑ i : Fin r, Φ (ξM i) * Φ (ηM i) = 0
        rw [← map_zero Φ]
        simp_rw [← map_mul]
        rw [← map_sum]
        congr 1; apply hinjM
        rw [map_sum, map_zero]
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hsum0
        rw [map_mul, hξM_map i, hηM_map i]
      · intro i j
        refine ⟨ζ' i j, ?_⟩
        change Φ (ξM i) * Φ (ηM j) = Φ (ηM ⟨0, by omega⟩) * Φ (ζM i j)
        rw [← map_mul, ← map_mul]
        congr 1; apply hinjM
        rw [map_mul, map_mul, hξM_map i, hηM_map j, hηM_map, hζM_map i j]
        exact hζ i j
    obtain ⟨D', hD'⟩ := hnot'
    exact hD' (hpetri' K' hK' D')
  dsimp only
  intro K hK D
  have hlin : (Place.orderSystem hF_Ω).LinearlyEquivalent K_Ω K :=
    hK_Ω.linearlyEquivalent hF_Ω hex_Ω (hg_Ω ▸ hK)
  exact (injective_petriMap_of_linearlyEquivalent_right hF_Ω D hlin).mp (hpetri_KΩ D)

/-- **Gieseker--Petri over an algebraically closed extension**: for every field `k : Type u` and
every genus `g ≥ 1`, there exist an algebraically closed field extension `Ω / k` in the same
universe `Type u` and a genus-`g` function field `F / Ω` satisfying Gieseker--Petri for every
canonical divisor `K` and every divisor `D`. -/
theorem exists_giesekerPetri_algClosed_over (k : Type u) [Field k]
    {g : ℕ} (hg1 : 1 ≤ g) :
    ∃ (Ω : Type u) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra k Ω)
      (F : Type u) (_ : Field F) (_ : Algebra Ω F),
      IsFunctionField Ω F ∧
      genus Ω F = g ∧
      ∀ (K : Divisor Ω F), K.IsRiemannRochDivisor g →
        ∀ (D : Divisor Ω F), Function.Injective (Divisor.petriMap D K) := by
  classical
  have _ : NeZero g := ⟨by omega⟩
  let K := AlgebraicClosure (LaurentSeries k)
  let W := standardEllipticCurve K
  let E := W.toAffine.FunctionField
  obtain ⟨hE, hgE, O, p, q, up, uq, hup, huq, hOp, hOq, hpq, hnontors⟩ :=
    exists_elliptic_nonTorsion_places k
  let L := LaurentSeries K
  let Ω := AlgebraicClosure L
  let _ : Algebra k K := ((algebraMap (LaurentSeries k) K).comp HahnSeries.C).toAlgebra
  let _ : Algebra k Ω :=
    ((algebraMap L Ω).comp ((HahnSeries.C : K →+* L).comp (algebraMap k K))).toAlgebra
  let F₁ := chainField hE O hup huq le_rfl g
  obtain ⟨fE, hfE_mem, hfE_ord, hfE_p, hfE_q⟩ :=
    exists_elliptic_base_function hE hgE hOp hOq hpq
  have hfE_ne : fE ≠ 0 := by
    intro h; rw [h, Place.ord_zero] at hfE_ord
    have h4 := four_le_ellipticPoleDegree (AlgebraicClosure (LaurentSeries k))
    omega
  have hfE_p1 : 1 ≤ p.ord fE := by omega
  have hfE_q1 : 1 ≤ q.ord fE := by omega
  have hspec : (fun _ : Fin g ↦ fE) ∈ chainSpecialSpace hE O hup huq g 1 := by
    refine ⟨fun _ ↦ by simpa using hfE_mem, fun i hi ↦ ?_⟩
    rw [coeff_placeLaurentHom_eq_zero_of_lt_ord hE q huq hfE_ne (by omega : (0 : ℤ) < q.ord fE),
      coeff_placeLaurentHom_eq_zero_of_lt_ord hE p hup hfE_ne (by omega : (0 : ℤ) < p.ord fE)]
  obtain ⟨xChain₁, hx_mem₁, hx_const₁⟩ :=
    exists_chainSection_lift hE O hup huq hgE hOp hOq hpq le_rfl le_rfl hspec
  have hFF₁ := isFunctionField_chainField hE O hup huq hgE hOp hOq hpq le_rfl
    hfE_mem hfE_ord hfE_p1 hfE_q1 hx_mem₁ hx_const₁
  have hF₁ : IsFunctionField L F₁ := hFF₁.2.2
  have hex₁ : IsIntegrallyClosedIn L F₁ := isIntegrallyClosedIn_chainField hE O hup huq le_rfl
  have hdeg_x₁_and_g := degree_poles_and_genus_chainField hE O hup huq hgE hOp hOq hpq le_rfl
    hfE_mem hfE_ord hfE_p1 hfE_q1 hx_mem₁ hx_const₁
  have hg₁ : genus L F₁ = g := hdeg_x₁_and_g.2
  let mkData : ∀ {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ), TwistedChainSpec K E :=
    fun {e} he u₀ ↦
      { hE := hE, hgE := hgE, O := O, p := p, q := q, up := up, uq := uq,
        hup := hup, huq := huq, hOp := hOp, hOq := hOq, hpq := hpq,
        e := e, he := he, u₀ := u₀, g := g, hg := inferInstance,
        fE := fE, hfE_mem := hfE_mem, hfE_ord := hfE_ord, hfE_p := hfE_p1, hfE_q := hfE_q1,
        xChain₁ := xChain₁, hx_mem₁ := hx_mem₁, hx_const₁ := hx_const₁ }
  let x₁ : F₁ :=
    algebraMap (chainAlg hE O hup huq le_rfl g) F₁
      (chainRingToAlg hE O hup huq le_rfl g ⟨xChain₁, ⟨1, hx_mem₁⟩⟩)
  have hx₁_tr : ¬ IsAlgebraic L x₁ := hFF₁.1
  have hx₁_ne : x₁ ≠ 0 := fun h0 ↦ hx₁_tr (h0 ▸ isAlgebraic_zero)
  have hdeg_x₁ : (Divisor.poles hF₁ (Units.mk0 x₁ hx₁_ne)).degree =
      ((ellipticPoleDegree K * g : ℕ) : ℤ) := hdeg_x₁_and_g.1
  have hxF_eq_base : ∀ {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ),
      (mkData he u₀).xF = chainFieldBaseChange hE O hup huq he u₀ x₁ := by
    intro e he u₀
    apply (twistedChainEval hE O hup huq he u₀
      ⟨0, Nat.pos_of_ne_zero (NeZero.ne g)⟩).injective
    rw [twistedChainEval_chainFieldBaseChange, chainEval_algebraMap, chainRingToAlg_val_apply,
      laurentSubst_ofPowerSeries]
    exact (mkData he u₀).eval_toF ⟨0, Nat.pos_of_ne_zero (NeZero.ne g)⟩ _
  have hM_field : ∀ (M : IntermediateField L Ω) [FiniteDimensional L M],
      ∃ (e : ℕ) (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ) (ψ : M →+* L)
        (Φ : M ⊗[L] F₁ →+* twistedChainField hE O hup huq he u₀ g),
        (∀ c : L, ψ (algebraMap L M c) = laurentSubst he u₀ c) ∧
        (∀ m : M, Φ (m ⊗ₜ[L] (1 : F₁)) =
          algebraMap L (twistedChainField hE O hup huq he u₀ g) (ψ m)) ∧
        (∀ a : F₁, Φ ((1 : M) ⊗ₜ[L] a) = chainFieldBaseChange hE O hup huq he u₀ a) ∧
        Function.Injective Φ ∧
        (∀ {n : ℕ} {v : Fin n → M ⊗[L] F₁},
          LinearIndependent M v → LinearIndependent L (fun r ↦ Φ (v r))) := by
    intro M hfdM
    obtain ⟨e, he, u₀, ψ, hψK, hψX⟩ := exists_laurentSeries_embedding_of_finite (K := K) (M := M)
    have hψL : ∀ c : L, ψ (algebraMap L M c) = laurentSubst he u₀ c :=
      laurentSubst_eq_of_ringHom he u₀ (ψ.comp (algebraMap L M)) hψK hψX
    obtain ⟨Φ, hΦm, hΦa, hΦinj, hΦdisj⟩ :=
      lift_tensor_injective_and_disjoint (g := g) hup huq hgE hOp hOq hpq he u₀ ψ hψL
    exact ⟨e, he, u₀, ψ, Φ, hψL, hΦm, hΦa, hΦinj, hΦdisj⟩
  have hF_Ω_field : IsField (Ω ⊗[L] F₁) :=
    tensor_algClosed_isField fun M hfdM ↦ by
      obtain ⟨e, he, u₀, ψ, Φ, _, _, _, hΦinj, _⟩ := hM_field M
      exact Function.Injective.isDomain Φ hΦinj
  let _ : Field (Ω ⊗[L] F₁) := hF_Ω_field.toField
  obtain ⟨hF_Ω, _, hdeg_poles_Ω⟩ := tensor_functionField_and_deg_poles hF₁ hF_Ω_field hx₁_tr
  have hdeg_tw_eq : ∀ {e : ℕ} (he : 1 ≤ e) (u₀ : (PowerSeries K)ˣ),
      (Divisor.poles (mkData he u₀).isFunctionField
        (Units.mk0 (chainFieldBaseChange hE O hup huq he u₀ x₁)
          ((map_ne_zero _).mpr hx₁_ne))).degree =
        (Divisor.poles hF₁ (Units.mk0 x₁ hx₁_ne)).degree := fun he u₀ ↦ by
    let D_tw := mkData he u₀
    have h1 : (Divisor.poles D_tw.isFunctionField
        (Units.mk0 D_tw.xF D_tw.xF_ne_zero)).degree =
        ((ellipticPoleDegree K * g : ℕ) : ℤ) := D_tw.degree_polesDivisor_and_genus.1
    have hu : Units.mk0 D_tw.xF D_tw.xF_ne_zero =
        Units.mk0 (chainFieldBaseChange hE O hup huq he u₀ x₁) ((map_ne_zero _).mpr hx₁_ne) :=
      Units.ext (hxF_eq_base he u₀)
    rw [hdeg_x₁, ← hu]
    exact h1
  have hg_Ω : genus Ω (Ω ⊗[L] F₁) = g :=
    genus_tensor_eq_of_finite_descent hF₁ hex₁ hg₁ hF_Ω_field hF_Ω hx₁_tr hdeg_poles_Ω
      fun M hfdM ↦ by
        obtain ⟨e, he, u₀, ψ, Φ, _, hΦm, hΦa, _, hΦdisj⟩ := hM_field M
        let D_tw := mkData he u₀
        exact ⟨D_tw.F, inferInstance, inferInstance, D_tw.isFunctionField,
          D_tw.isIntegrallyClosedIn, ψ, chainFieldBaseChange hE O hup huq he u₀, Φ,
          D_tw.degree_polesDivisor_and_genus.2, hΦm, hΦa, hdeg_tw_eq he u₀, hΦdisj⟩
  have _ : Infinite L := by
    refine Infinite.of_injective (fun n : ℕ ↦ HahnSeries.single (n : ℤ) (1 : K)) fun m n h ↦ ?_
    have h1 : (HahnSeries.single (m : ℤ) (1 : K)).coeff (m : ℤ) =
        (HahnSeries.single (n : ℤ) (1 : K)).coeff (m : ℤ) :=
      congrArg (fun x : LaurentSeries K ↦ x.coeff (m : ℤ)) h
    rw [HahnSeries.coeff_single_same] at h1
    by_contra hne
    rw [HahnSeries.coeff_single_of_ne (by omega : (m : ℤ) ≠ (n : ℤ))] at h1
    exact one_ne_zero h1
  obtain ⟨K₁, hK₁, hK₁0, hK₁disj⟩ := exists_effective_canonical_disjoint hF₁ hex₁
    (by omega : 1 ≤ genus L F₁) (Divisor.poles hF₁ (Units.mk0 x₁ hx₁_ne)).support
  rw [hg₁] at hK₁
  have hK₁fin : ∀ P ∈ K₁.support, x₁ ∈ P.integers := fun P hP ↦ by
    have hnot := Finset.disjoint_left.mp hK₁disj hP
    rw [WeilDivisor.mem_support_iff, not_not, Divisor.coeff_poles, Units.val_mk0] at hnot
    exact P.mem_integers_iff_ord_nonneg.mpr (by
      have : -P.ord x₁ ≤ 0 := by omega
      omega)
  have hpetri := petri_injective_tensor_of_finite_descent hF₁ hex₁ hg1 hg₁ hF_Ω_field hF_Ω hg_Ω
    hx₁_tr hdeg_poles_Ω K₁ hK₁ hK₁0 hK₁fin fun M hfdM ↦ by
      obtain ⟨e, he, u₀, ψ, Φ, _, hΦm, hΦa, _, hΦdisj⟩ := hM_field M
      let D_tw := mkData he u₀
      exact ⟨D_tw.F, inferInstance, inferInstance, D_tw.isFunctionField, D_tw.isIntegrallyClosedIn,
        laurentSubst he u₀, ψ, chainFieldBaseChange hE O hup huq he u₀, Φ,
        D_tw.degree_polesDivisor_and_genus.2, chainFieldBaseChange_scalar hE O hup huq he u₀,
        hΦm, hΦa, hdeg_tw_eq he u₀, hΦdisj, D_tw.petri_injective hnontors⟩
  exact ⟨Ω, inferInstance, inferInstance, inferInstance, Ω ⊗[L] F₁, inferInstance, inferInstance,
    hF_Ω, hg_Ω, hpetri⟩

end ChainPetriClosure

end AlgebraicGeometry
