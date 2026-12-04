module

public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic
public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.HarmonicPenalty

import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Brezzi
import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
import TauCeti.Analysis.InnerProductSpace.LaxMilgram
import TauCeti.Analysis.InnerProductSpace.WeakSolution
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Babuška–Brezzi Saddle-Point Well-Posedness, Fortin Criterion, Strang Lemmas, and SIPG Error

Unified finite element, mixed, nonconforming, and symmetric interior-penalty DG foundations under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

1. **Babuška–Brezzi Saddle-Point Equivalence & Quasi-Optimal Mixed Error**:
   `saddlePointBlockOp`, `brezzi_saddlePoint_wellPosed_iff`,
   `brezzi_saddlePoint_coercive_wellPosed_iff`, `norm_saddlePointBlockOp_inverse_apply_le`, and
   `brezzi_mixedError_quasiOptimal`.
2. **Fortin Criterion, Hilbert Converse, and Stokes-Like Mixed Witnesses**:
   `fortinOperator_discreteInfSup_transfer`, `exists_fortinOperator_of_discreteInfSup`,
   `exists_fortinProjection_of_discreteInfSup`, and stable/spurious-mode witnesses on
   `EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)`.
3. **Strang's First and Second Lemmas**:
   `bilinearCrimeResidual`, `linearCrimeResidual`, `consistencyResidual`,
   `strangFirstLemma_variationalCrime_error`, `strangSecondLemma_nonconforming_error`, and a
   `EuclideanSpace ℝ (Fin 2)` witness with positive consistency error.
4. **SIPG Discrete Coercivity, Energy Error, Aubin–Nitsche `L²` Duality, and Penalty Sharpness**:
   `sipgExtendedEnergySq`, `sipgPoisson_discrete_coercive`, `sipgPoisson_existsUnique_solution`,
   `sipgPoisson_coercivity_energyError`, `sipg_aubinNitsche_l2Error`, and `Fin 2` sharpness
   witnesses (`γ = 5 / 2` versus `γ ≤ 1`).
-/

public section

noncomputable section

open scoped InnerProductSpace NNReal
open NumericalAnalysis.DiscontinuousGalerkin

namespace NumericalAnalysis.BrezziFETIBayesInv

/-! ### 1. Saddle-Point Block Operator, Full Babuška–Brezzi Equivalence, and Mixed Error -/

section SaddlePointBlock

variable {V Q : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Block saddle-point operator `T (u, p) = (a u + b.flip p, b u)` mapping `V × Q` continuously
and linearly into `StrongDual ℝ V × StrongDual ℝ Q`. -/
def saddlePointBlockOp (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) :
    (V × Q) →L[ℝ] StrongDual ℝ V × StrongDual ℝ Q :=
  (a.comp (ContinuousLinearMap.fst ℝ V Q) + b.flip.comp (ContinuousLinearMap.snd ℝ V Q)).prod
    (b.comp (ContinuousLinearMap.fst ℝ V Q))

/-- Definitional unfolding of `saddlePointBlockOp`. -/
lemma saddlePointBlockOp_def (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) :
    saddlePointBlockOp a b =
      (a.comp (ContinuousLinearMap.fst ℝ V Q) + b.flip.comp (ContinuousLinearMap.snd ℝ V Q)).prod
        (b.comp (ContinuousLinearMap.fst ℝ V Q)) := by rfl

/-- Evaluation formula for `saddlePointBlockOp`. -/
@[simp, grind =]
lemma saddlePointBlockOp_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) (up : V × Q) :
    saddlePointBlockOp a b up = (a up.1 + b.flip up.2, b up.1) := by rfl

/-- First-component pairing formula `(saddlePointBlockOp a b (u, p)).1 v = a u v + b v p`. -/
lemma saddlePointBlockOp_apply_fst_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (up : V × Q) (v : V) :
    (saddlePointBlockOp a b up).1 v = a up.1 v + b v up.2 := by rfl

/-- Second-component pairing formula `(saddlePointBlockOp a b (u, p)).2 q = b u q`. -/
lemma saddlePointBlockOp_apply_snd_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (up : V × Q) (q : Q) :
    (saddlePointBlockOp a b up).2 q = b up.1 q := by rfl

/-- Equivalence between `saddlePointBlockOp a b up = (f, g)` and the saddle-point equations. -/
lemma saddlePointBlockOp_eq_iff (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    (up : V × Q) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    saddlePointBlockOp a b up = (f, g) ↔
      (∀ v : V, a up.1 v + b v up.2 = f v) ∧ (∀ q : Q, b up.1 q = g q) := by
  rw [Prod.ext_iff, ContinuousLinearMap.ext_iff, ContinuousLinearMap.ext_iff]
  simp only [saddlePointBlockOp_apply_fst_apply, saddlePointBlockOp_apply_snd_apply]

end SaddlePointBlock

section BabushkaBrezziWellPosed

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q]

private lemma exists_multiplier_lift_of_infSup (b : V →L[ℝ] Q →L[ℝ] ℝ) {β : ℝ}
    (hb : b.flip.SatisfiesInfSupWith β) :
    ∃ L_Q : StrongDual ℝ V →L[ℝ] Q,
      ∀ ρ : StrongDual ℝ V, (∀ v₀ ∈ b.ker, ρ v₀ = 0) → ∀ v : V, b v (L_Q ρ) = ρ v := by
  let R : StrongDual ℝ V ≃ₗᵢ[ℝ] V := (InnerProductSpace.toDual ℝ V).symm
  let S : Q →L[ℝ] V := R.toContinuousLinearEquiv.toContinuousLinearMap.comp b.flip
  have hS_in (q : Q) (v : V) : ⟪S q, v⟫_ℝ = b v q := InnerProductSpace.toDual_symm_apply
  have hanti : AntilipschitzWith β⁻¹.toNNReal S := S.antilipschitz_of_bound fun q ↦ by
    rw [Real.coe_toNNReal', max_eq_left (inv_nonneg.mpr hb.pos.le), le_inv_mul_iff₀ hb.pos,
      show ‖S q‖ = ‖b.flip q‖ from R.norm_map _]; exact hb.mul_norm_le q
  have : CompleteSpace S.range := (hanti.isClosed_range S.uniformContinuous).completeSpace_coe
  let S' : Q →L[ℝ] S.range := S.codRestrict S.range fun q ↦ ⟨q, rfl⟩
  have hS'_ker : S'.ker = ⊥ := (Submodule.eq_bot_iff _).mpr fun q hq ↦
    (Submodule.eq_bot_iff _).mp hb.ker_eq_bot q <| R.injective <| by
      have hSq0 : S q = 0 := congrArg Subtype.val (show S' q = 0 from hq); simpa [S] using hSq0
  let S_eq := ContinuousLinearEquiv.ofBijective S' hS'_ker
    (Submodule.eq_top_iff'.mpr fun ⟨_, ⟨q, rfl⟩⟩ ↦ ⟨q, rfl⟩)
  let L_Q : StrongDual ℝ V →L[ℝ] Q := S_eq.symm.toContinuousLinearMap.comp
    (S.range.orthogonalProjectionOnto.comp R.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨L_Q, fun ρ hρ v ↦ ?_⟩
  have hmem : R ρ ∈ S.range := by
    rw [← S.range.orthogonal_orthogonal, Submodule.mem_orthogonal, S.orthogonal_range]
    intro v₀ hv₀
    have hv₀k : v₀ ∈ b.ker := LinearMap.mem_ker.mpr <| ContinuousLinearMap.ext fun q ↦ by
      have hadj : ⟪S.adjoint v₀, q⟫_ℝ = ⟪v₀, S q⟫_ℝ := S.adjoint_inner_left q v₀
      rw [show S.adjoint v₀ = 0 from hv₀, inner_zero_left, real_inner_comm, hS_in] at hadj
      simpa using hadj.symm
    rw [real_inner_comm, show ⟪R ρ, v₀⟫_ℝ = ρ v₀ from InnerProductSpace.toDual_symm_apply]
    exact hρ v₀ hv₀k
  have hS_val : S (L_Q ρ) = R ρ := congrArg Subtype.val <| by
    change S_eq (S_eq.symm (S.range.orthogonalProjectionOnto (R ρ))) = ⟨R ρ, hmem⟩
    rw [S_eq.apply_symm_apply]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨R ρ, hmem⟩
  calc b v (L_Q ρ) = ⟪S (L_Q ρ), v⟫_ℝ := (hS_in _ _).symm
    _ = ⟪R ρ, v⟫_ℝ := by rw [hS_val]
    _ = ρ v := InnerProductSpace.toDual_symm_apply

private lemma exists_rightInverse_of_infSup (b : V →L[ℝ] Q →L[ℝ] ℝ) {β : ℝ}
    (hb : b.flip.SatisfiesInfSupWith β) :
    ∃ R : StrongDual ℝ Q →L[ℝ] V, ‖R‖ ≤ β⁻¹ ∧
      ∀ (g : StrongDual ℝ Q) (q : Q), b (R g) q = g q := by
  let R₀ : StrongDual ℝ V ≃ₗᵢ[ℝ] V := (InnerProductSpace.toDual ℝ V).symm
  let S : Q →L[ℝ] V := R₀.toContinuousLinearEquiv.toContinuousLinearMap.comp b.flip
  have hS_in (q : Q) (v : V) : ⟪S q, v⟫_ℝ = b v q := InnerProductSpace.toDual_symm_apply
  obtain ⟨R₁, hR₁n, -, hR₁e⟩ :=
    LinearMap.exists_continuousLinearMap_inner_apply_eq_of_mul_norm_le S.toLinearMap
      (LinearMap.id : Q →ₗ[ℝ] Q) hb.pos fun q ↦ by
        simpa [show ‖S q‖ = ‖b.flip q‖ from R₀.norm_map _] using hb.mul_norm_le q
  let R : StrongDual ℝ Q →L[ℝ] V :=
    R₁.comp (InnerProductSpace.toDual ℝ Q).symm.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨R, R.opNorm_le_bound (inv_nonneg.mpr hb.pos.le) fun g ↦ ?_, fun g q ↦ ?_⟩
  · calc ‖R g‖ ≤ ‖R₁‖ * ‖(InnerProductSpace.toDual ℝ Q).symm g‖ := R₁.le_opNorm _
      _ = ‖R₁‖ * ‖g‖ := by rw [(InnerProductSpace.toDual ℝ Q).symm.norm_map]
      _ ≤ β⁻¹ * ‖g‖ := mul_le_mul_of_nonneg_right hR₁n (norm_nonneg g)
  · have h1 := hR₁e ((InnerProductSpace.toDual ℝ Q).symm g) q; rw [real_inner_comm] at h1
    calc b (R g) q = ⟪S q, R g⟫_ℝ := (hS_in _ _).symm
      _ = ⟪(InnerProductSpace.toDual ℝ Q).symm g, q⟫_ℝ := h1
      _ = g q := InnerProductSpace.toDual_symm_apply

omit [CompleteSpace V] [CompleteSpace Q] in
private lemma infSup_of_saddlePoint_isInvertible {a : V →L[ℝ] V →L[ℝ] ℝ}
    {b : V →L[ℝ] Q →L[ℝ] ℝ} (hinv : (saddlePointBlockOp a b).IsInvertible) :
    ∃ β : ℝ, b.flip.SatisfiesInfSupWith β := by
  let T := saddlePointBlockOp a b; let Tinv := T.inverse
  by_cases hzero : ‖Tinv‖ = 0
  · refine ⟨1, ContinuousLinearMap.satisfiesInfSupWith_iff.mpr ⟨zero_lt_one, fun q ↦ ?_⟩⟩
    have hq0 : ‖((0 : V), q)‖ = 0 := le_antisymm (calc ‖((0 : V), q)‖
      _ = ‖Tinv (T ((0 : V), q))‖ := by rw [hinv.inverse_apply_self]
      _ ≤ ‖Tinv‖ * ‖T ((0 : V), q)‖ := Tinv.le_opNorm _
      _ = 0 := by rw [hzero, zero_mul]) (norm_nonneg _)
    simp [show ‖q‖ = 0 by simpa using hq0]
  · have hpos : 0 < ‖Tinv‖ := lt_of_le_of_ne (norm_nonneg Tinv) (Ne.symm hzero)
    refine ⟨‖Tinv‖⁻¹, ContinuousLinearMap.satisfiesInfSupWith_iff.mpr ⟨inv_pos.mpr hpos,
      fun q ↦ ?_⟩⟩
    rw [inv_mul_le_iff₀ hpos]
    have hTq : T ((0 : V), q) = (b.flip q, 0) := by ext v <;> simp [T]
    calc ‖q‖ ≤ ‖((0 : V), q)‖ := le_max_right _ _
      _ = ‖Tinv (T ((0 : V), q))‖ := by rw [hinv.inverse_apply_self]
      _ ≤ ‖Tinv‖ * ‖T ((0 : V), q)‖ := Tinv.le_opNorm _
      _ = ‖Tinv‖ * ‖b.flip q‖ := by rw [hTq]; simp [Prod.norm_def]

private lemma saddlePointBlockOp_rightInverse_of_components (a : V →L[ℝ] V →L[ℝ] ℝ)
    (b : V →L[ℝ] Q →L[ℝ] ℝ) (haK : (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).IsInvertible)
    {β : ℝ} (hb : b.flip.SatisfiesInfSupWith β) :
    ∃ Tinv : StrongDual ℝ V × StrongDual ℝ Q →L[ℝ] V × Q,
      saddlePointBlockOp a b ∘L Tinv = .id ℝ (StrongDual ℝ V × StrongDual ℝ Q) ∧
      Tinv ∘L saddlePointBlockOp a b = .id ℝ (V × Q) := by
  let K := b.ker; let a_K := a.bilinearComp K.subtypeL K.subtypeL
  obtain ⟨R, -, hR_eq⟩ := exists_rightInverse_of_infSup b hb
  obtain ⟨L_Q, hLQ⟩ := exists_multiplier_lift_of_infSup b hb
  let u_g := R.comp (ContinuousLinearMap.snd ℝ (StrongDual ℝ V) (StrongDual ℝ Q))
  let rhs_K : StrongDual ℝ V × StrongDual ℝ Q →L[ℝ] StrongDual ℝ K :=
    ((ContinuousLinearMap.compL ℝ K V ℝ).flip K.subtypeL).comp
      (ContinuousLinearMap.fst ℝ (StrongDual ℝ V) (StrongDual ℝ Q) - a.comp u_g)
  let u_0 := K.subtypeL.comp (a_K.inverse.comp rhs_K); let u_map := u_0 + u_g
  let ρ_map := ContinuousLinearMap.fst ℝ (StrongDual ℝ V) (StrongDual ℝ Q) - a.comp u_map
  let Tinv := u_map.prod (L_Q.comp ρ_map)
  have hright_fg (fg : StrongDual ℝ V × StrongDual ℝ Q) :
      saddlePointBlockOp a b (Tinv fg) = fg := by
    rw [saddlePointBlockOp_eq_iff]
    have hρk : ∀ v₀ ∈ b.ker, ρ_map fg v₀ = 0 := fun v₀ hv₀ ↦ by
      have haK_eq : a (u_0 fg) v₀ = fg.1 v₀ - a (u_g fg) v₀ :=
        congrArg (fun ℓ : StrongDual ℝ K ↦ ℓ ⟨v₀, hv₀⟩) (haK.self_apply_inverse (rhs_K fg))
      change fg.1 v₀ - a (u_0 fg + u_g fg) v₀ = 0; rw [map_add, add_apply]; linarith
    refine ⟨fun v ↦ ?_, fun q ↦ ?_⟩
    · have hp_eq := hLQ (ρ_map fg) hρk v
      change b v (L_Q (ρ_map fg)) = fg.1 v - a (u_map fg) v at hp_eq
      change a (u_map fg) v + b v (L_Q (ρ_map fg)) = fg.1 v; linarith
    · have hk : b (u_0 fg) = 0 := (a_K.inverse (rhs_K fg)).2
      change b (u_0 fg + u_g fg) q = fg.2 q
      rw [map_add, add_apply, show b (u_0 fg) q = 0 by simp [hk], zero_add]; exact hR_eq fg.2 q
  refine ⟨Tinv, ContinuousLinearMap.ext hright_fg, ContinuousLinearMap.ext fun up ↦ ?_⟩
  let fg := saddlePointBlockOp a b up
  have hfg := (saddlePointBlockOp_eq_iff a b (Tinv fg) fg.1 fg.2).mp (hright_fg fg)
  have hdu_ker : (Tinv fg).1 - up.1 ∈ K := LinearMap.mem_ker.mpr <|
    ContinuousLinearMap.ext fun q ↦ by
      change b ((Tinv fg).1 - up.1) q = 0; rw [map_sub, sub_apply, hfg.2 q]; exact sub_self _
  have haK_du : a_K ⟨(Tinv fg).1 - up.1, hdu_ker⟩ = 0 := by
    ext ⟨v₀, hv₀⟩; have h1 := hfg.1 v₀; have h2 : a up.1 v₀ + b v₀ up.2 = fg.1 v₀ := rfl
    have hk : b v₀ = 0 := hv₀; change a ((Tinv fg).1 - up.1) v₀ = 0
    rw [map_sub, sub_apply]; simp only [hk, zero_apply] at h1 h2; linarith
  have hu_eq : (Tinv fg).1 = up.1 :=
    sub_eq_zero.mp (congrArg Subtype.val (haK.injective (haK_du.trans a_K.map_zero.symm)))
  have hdp_ker : (Tinv fg).2 - up.2 ∈ b.flip.ker := LinearMap.mem_ker.mpr <|
    ContinuousLinearMap.ext fun w ↦ by
      have h1 := hfg.1 w; have h2 : a up.1 w + b w up.2 = fg.1 w := rfl
      rw [hu_eq] at h1; change b w ((Tinv fg).2 - up.2) = 0; rw [map_sub]; linarith
  exact Prod.ext hu_eq (sub_eq_zero.mp ((Submodule.eq_bot_iff _).mp hb.ker_eq_bot _ hdp_ker))

/-- **Full Babuška–Brezzi–Fortin Saddle-Point Equivalence.** On real Hilbert spaces `V` and `Q`,
`saddlePointBlockOp a b : V × Q →L[ℝ] StrongDual ℝ V × StrongDual ℝ Q` is invertible iff
`a.bilinearComp b.ker.subtypeL b.ker.subtypeL` is invertible and `b.flip` satisfies LBB inf–sup. -/
theorem brezzi_saddlePoint_wellPosed_iff (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ) :
    (saddlePointBlockOp a b).IsInvertible ↔
      (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).IsInvertible ∧
        ∃ β : ℝ, b.flip.SatisfiesInfSupWith β := by
  let K := b.ker; have : CompleteSpace K := b.isClosed_ker.completeSpace_coe
  let a_K := a.bilinearComp K.subtypeL K.subtypeL
  constructor
  · intro hinv
    obtain ⟨β, hb⟩ := infSup_of_saddlePoint_isInvertible hinv
    obtain ⟨L_Q, hLQ⟩ := exists_multiplier_lift_of_infSup b hb
    let T := saddlePointBlockOp a b; let Tinv := T.inverse
    let E : StrongDual ℝ K →L[ℝ] StrongDual ℝ V :=
      (ContinuousLinearMap.compL ℝ V K ℝ).flip K.orthogonalProjectionOnto
    let inv0 : StrongDual ℝ K →L[ℝ] V := (ContinuousLinearMap.fst ℝ V Q).comp
      (Tinv.comp ((ContinuousLinearMap.inl ℝ (StrongDual ℝ V) (StrongDual ℝ Q)).comp E))
    let K_inv := inv0.codRestrict K fun ℓ_K ↦ by
      change b (inv0 ℓ_K) = 0
      simpa [T, inv0] using congrArg Prod.snd (hinv.self_apply_inverse (E ℓ_K, 0))
    have haK_left : a_K ∘L K_inv = .id ℝ (StrongDual ℝ K) := by
      ext ℓ_K v₀
      have hfst : (T (Tinv (E ℓ_K, 0))).1 v₀.1 = (E ℓ_K) v₀.1 :=
        congrArg (fun p : StrongDual ℝ V × StrongDual ℝ Q ↦ p.1 v₀.1)
          (hinv.self_apply_inverse (E ℓ_K, 0))
      have hk : b v₀.1 = 0 := v₀.2
      calc a_K (K_inv ℓ_K) v₀ = a (inv0 ℓ_K) v₀.1 + b v₀.1 (Tinv (E ℓ_K, 0)).2 := by simp [hk]; rfl
        _ = ℓ_K (K.orthogonalProjectionOnto v₀.1) := hfst
        _ = ℓ_K v₀ := by rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v₀]
    have haK_right : K_inv ∘L a_K = .id ℝ K := by
      ext1 u₀; apply Subtype.ext; let ρ := E (a_K u₀) - a u₀.1
      have hρk : ∀ v₀ ∈ b.ker, ρ v₀ = 0 := fun v₀ hv₀ ↦ by
        change (a_K u₀) (K.orthogonalProjectionOnto v₀) - a u₀.1 v₀ = 0
        rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v₀, hv₀⟩]; exact sub_self _
      have hT : T (u₀.1, L_Q ρ) = (E (a_K u₀), 0) := (saddlePointBlockOp_eq_iff _ _ _ _ _).mpr
        ⟨fun v ↦ by have hbv := hLQ ρ hρk v; simp only [ρ, sub_apply] at hbv; linarith,
          fun q ↦ by simp [show b u₀.1 = 0 from u₀.2]⟩
      exact congrArg Prod.fst (hT ▸ hinv.inverse_apply_self (u₀.1, L_Q ρ))
    exact ⟨ContinuousLinearMap.IsInvertible.of_inverse haK_left haK_right, ⟨β, hb⟩⟩
  · rintro ⟨haK, ⟨β, hb⟩⟩
    obtain ⟨Tinv, h1, h2⟩ := saddlePointBlockOp_rightInverse_of_components a b haK hb
    exact ContinuousLinearMap.IsInvertible.of_inverse h1 h2

private lemma sq_apply_le_mul_self_of_symm_nonneg {K : Type*}
    [SeminormedAddCommGroup K] [NormedSpace ℝ K] {B : K →L[ℝ] K →L[ℝ] ℝ}
    (hSymm : ∀ x y : K, B x y = B y x) (hnn : ∀ x : K, 0 ≤ B x x) (x y : K) :
    B x y ^ 2 ≤ B x x * B y y := by
  by_cases hy : B y y = 0
  · have hlin (t : ℝ) : 0 ≤ B x x - 2 * t * B x y := by
      have h0 := hnn (x - t • y)
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] at h0
      rw [hSymm y x, hy] at h0; linarith
    have hBxy : B x y = 0 := by
      by_contra hne
      have hbad := hlin ((B x x + 1) / (2 * B x y))
      have hmul : 2 * ((B x x + 1) / (2 * B x y)) * B x y = B x x + 1 := by field_simp [hne]
      linarith
    rw [hBxy, hy]; simp
  · have hypos : 0 < B y y := lt_of_le_of_ne (hnn y) (Ne.symm hy)
    have hz := hnn ((B y y) • x - (B x y) • y)
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] at hz; rw [hSymm y x] at hz
    nlinarith [nonneg_of_mul_nonneg_right (by linarith : 0 ≤ B y y * (B y y * B x x - B x y ^ 2))
      hypos]

private lemma exists_coercive_of_isInvertible_of_symm_nonneg {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {B : K →L[ℝ] K →L[ℝ] ℝ} (hinv : B.IsInvertible)
    (hSymm : ∀ x y : K, B x y = B y x) (hnn : ∀ x : K, 0 ≤ B x x) :
    ∃ α : ℝ, 0 < α ∧ ∀ x : K, α * ‖x‖ ^ 2 ≤ B x x := by
  by_cases hK : Nontrivial K
  · obtain ⟨β, hβ⟩ := (B.isInvertible_iff_infSup_and_isAdjointNondegenerate.mp hinv).1
    obtain ⟨x₀, hx₀⟩ := exists_ne (0 : K)
    have hBx₀ : 0 < ‖B x₀‖ :=
      lt_of_lt_of_le (mul_pos hβ.pos (norm_pos_iff.mpr hx₀)) (hβ.mul_norm_le x₀)
    have hBnorm : 0 < ‖B‖ := by
      by_contra hle0; have hle := B.le_opNorm x₀
      rw [le_antisymm (not_lt.mp hle0) (norm_nonneg B), zero_mul] at hle; linarith
    refine ⟨β ^ 2 / ‖B‖, div_pos (sq_pos_of_pos hβ.pos) hBnorm, fun x ↦ ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · let y : K := (InnerProductSpace.toDual ℝ K).symm (B x)
      have hy_norm : ‖y‖ = ‖B x‖ := (InnerProductSpace.toDual ℝ K).symm.norm_map (B x)
      have hxy : B x y = ‖B x‖ ^ 2 := by
        calc B x y = ⟪y, y⟫_ℝ := InnerProductSpace.toDual_symm_apply.symm
          _ = ‖B x‖ ^ 2 := by rw [real_inner_self_eq_norm_sq, hy_norm]
      have hyy : B y y ≤ ‖B‖ * ‖B x‖ ^ 2 :=
        (le_abs_self _).trans ((B.le_opNorm₂ y y).trans (by rw [hy_norm]; ring_nf; exact le_rfl))
      have hcs := sq_apply_le_mul_self_of_symm_nonneg hSymm hnn x y; rw [hxy] at hcs
      have hBx_pos : 0 < ‖B x‖ :=
        lt_of_lt_of_le (mul_pos hβ.pos (norm_pos_iff.mpr hx)) (hβ.mul_norm_le x)
      have h2 : ‖B x‖ ^ 2 ≤ B x x * ‖B‖ := le_of_mul_le_mul_right
        (by linarith [hcs.trans (mul_le_mul_of_nonneg_left hyy (hnn x))]) (sq_pos_of_pos hBx_pos)
      have h3 : (β * ‖x‖) ^ 2 ≤ ‖B x‖ ^ 2 := by
        simpa only [sq] using mul_self_le_mul_self (mul_nonneg hβ.pos.le (norm_nonneg x))
          (hβ.mul_norm_le x)
      rw [div_mul_eq_mul_div, div_le_iff₀ hBnorm]; nlinarith
  · rw [not_nontrivial_iff_subsingleton] at hK
    exact ⟨1, zero_lt_one, fun x ↦ by rw [Subsingleton.elim x 0]; simp⟩

omit [CompleteSpace Q] in
private lemma isInvertible_kernel_of_coercive (a : V →L[ℝ] V →L[ℝ] ℝ) (b : V →L[ℝ] Q →L[ℝ] ℝ)
    {α : ℝ} (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v) :
    (a.bilinearComp b.ker.subtypeL b.ker.subtypeL).IsInvertible := by
  have : CompleteSpace b.ker := b.isClosed_ker.completeSpace_coe
  have haK : IsCoercive (a.bilinearComp b.ker.subtypeL b.ker.subtypeL) := ⟨α, hα, fun z ↦ by
    change α * ‖z‖ * ‖z‖ ≤ a z.1 z.1; rw [← Submodule.norm_coe, mul_assoc, ← sq]; exact ha z.1 z.2⟩
  exact ContinuousLinearMap.IsInvertible.of_inverse (g := haK.solutionOfFunctional)
    (ContinuousLinearMap.ext fun ℓ ↦ ContinuousLinearMap.ext fun z ↦
      haK.apply_solutionOfFunctional_eq ℓ z)
    (ContinuousLinearMap.ext fun z ↦ (haK.eq_solutionOfFunctional (fun _ ↦ rfl)).symm)

/-- **Coercive Babuška–Brezzi Saddle-Point Well-Posedness Equivalence.** When `a` is symmetric and
positive semidefinite on `b.ker`, invertibility of `saddlePointBlockOp a b` is equivalent to
strict coercivity of `a` on `b.ker` together with the LBB inf–sup condition on `b.flip`. -/
theorem brezzi_saddlePoint_coercive_wellPosed_iff
    {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    (ha_symm : ∀ u ∈ b.ker, ∀ v ∈ b.ker, a u v = a v u) (ha_nn : ∀ v ∈ b.ker, 0 ≤ a v v) :
    (saddlePointBlockOp a b).IsInvertible ↔
      (∃ α > 0, ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v) ∧ (∃ β > 0, b.flip.SatisfiesInfSupWith β) := by
  have : CompleteSpace b.ker := b.isClosed_ker.completeSpace_coe
  constructor
  · intro hinv
    obtain ⟨haK, ⟨β, hβ⟩⟩ := (brezzi_saddlePoint_wellPosed_iff a b).mp hinv
    obtain ⟨α, hα, hc⟩ := exists_coercive_of_isInvertible_of_symm_nonneg haK
      (fun x y ↦ ha_symm x.1 x.2 y.1 y.2) (fun x ↦ ha_nn x.1 x.2)
    exact ⟨⟨α, hα, fun v hv ↦ hc ⟨v, hv⟩⟩, ⟨β, hβ.pos, hβ⟩⟩
  · rintro ⟨⟨α, hα, ha⟩, ⟨β, -, hb⟩⟩
    exact (brezzi_saddlePoint_wellPosed_iff a b).mpr
      ⟨isInvertible_kernel_of_coercive a b hα ha, ⟨β, hb⟩⟩

/-- **Sharp Brezzi Saddle-Point Inverse Stability Bounds.** Under coercivity of `a` on `b.ker`
(`α > 0`) and LBB inf–sup stability of `b.flip` (`β > 0`), `saddlePointBlockOp a b` is invertible
and its inverse satisfies the sharp Brezzi primal and multiplier stability bounds. -/
theorem norm_saddlePointBlockOp_inverse_apply_le
    {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ} {α β : ℝ}
    (hα : 0 < α) (ha : ∀ v ∈ b.ker, α * ‖v‖ ^ 2 ≤ a v v)
    (hb : b.flip.SatisfiesInfSupWith β) (f : StrongDual ℝ V) (g : StrongDual ℝ Q) :
    (saddlePointBlockOp a b).IsInvertible ∧
      ‖((saddlePointBlockOp a b).inverse (f, g)).1‖ ≤
        (1 / α) * ‖f‖ + (1 / β) * (1 + ‖a‖ / α) * ‖g‖ ∧
      ‖((saddlePointBlockOp a b).inverse (f, g)).2‖ ≤
        (1 / β) * (1 + ‖a‖ / α) * ‖f‖ + (‖a‖ / β ^ 2) * (1 + ‖a‖ / α) * ‖g‖ := by
  have hinv := (brezzi_saddlePoint_wellPosed_iff a b).mpr
    ⟨isInvertible_kernel_of_coercive a b hα ha, ⟨β, hb⟩⟩
  have hsol : (saddlePointBlockOp a b).inverse (f, g) =
      ContinuousLinearMap.brezziSolution a b hα ha hb f g := by
    rw [hinv.inverse_apply_eq]; symm
    rw [saddlePointBlockOp_eq_iff, ContinuousLinearMap.brezziSolution_fst,
      ContinuousLinearMap.brezziSolution_snd]
    exact ⟨ContinuousLinearMap.brezziPrimal_eq a b hα ha hb f g,
      ContinuousLinearMap.brezziConstraint_eq a b hα ha hb f g⟩
  refine ⟨hinv, ?_, ?_⟩
  · rw [hsol, ContinuousLinearMap.brezziSolution_fst]
    exact ContinuousLinearMap.norm_brezziPrimal_le a b hα ha hb f g
  · rw [hsol, ContinuousLinearMap.brezziSolution_snd]
    exact ContinuousLinearMap.norm_brezziMultiplier_le a b hα ha hb f g

end BabushkaBrezziWellPosed

section MixedQuasiOptimal

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- **Combined Brezzi–Falk Quasi-Optimal Mixed Error Theorem.** Under discrete kernel coercivity
`αh > 0` on `Z_h = (b.bilinearComp V_h.subtypeL Q_h.subtypeL).ker` and discrete LBB inf–sup
stability `βh > 0`, both primal and multiplier errors satisfy quasi-optimal best-approximation
bounds, and under kernel-conformity `Z_h ⊆ b.ker` the primal error decouples from the multiplier.
-/
theorem brezzi_mixedError_quasiOptimal
    {a : V →L[ℝ] V →L[ℝ] ℝ} {b : V →L[ℝ] Q →L[ℝ] ℝ}
    {V_h : Submodule ℝ V} [CompleteSpace V_h] {Q_h : Submodule ℝ Q} [CompleteSpace Q_h]
    {f : StrongDual ℝ V} {g : StrongDual ℝ Q} {u u_h : V} {p p_h : Q} {αh βh : ℝ}
    (hu_eq : ∀ v : V, a u v + b v p = f v) (hb_eq : ∀ q : Q, b u q = g q)
    (hu_h_mem : u_h ∈ V_h) (hp_h_mem : p_h ∈ Q_h)
    (hu_h_eq : ∀ v_h ∈ V_h, a u_h v_h + b v_h p_h = f v_h)
    (hb_h_eq : ∀ q_h ∈ Q_h, b u_h q_h = g q_h) (hαh : 0 < αh)
    (ha_h : ∀ z_h ∈ (b.bilinearComp V_h.subtypeL Q_h.subtypeL).ker,
      αh * ‖(z_h : V)‖ ^ 2 ≤ a z_h z_h)
    (hb_h : (b.bilinearComp V_h.subtypeL Q_h.subtypeL).flip.SatisfiesInfSupWith βh)
    {v_h : V} (hv_h : v_h ∈ V_h) {q_h : Q} (hq_h : q_h ∈ Q_h) :
    ‖u - u_h‖ ≤ (1 + ‖a‖ / αh) * (1 + ‖b‖ / βh) * ‖u - v_h‖ + (‖b‖ / αh) * ‖p - q_h‖ ∧
      ‖p - p_h‖ ≤ (‖a‖ / βh) * ‖u - u_h‖ + (1 + ‖b‖ / βh) * ‖p - q_h‖ ∧
      ‖p - p_h‖ ≤ (‖a‖ / βh) * (1 + ‖a‖ / αh) * (1 + ‖b‖ / βh) * ‖u - v_h‖ +
        (1 + ‖b‖ / βh + ‖a‖ * ‖b‖ / (αh * βh)) * ‖p - q_h‖ ∧
      ((∀ z_h ∈ (b.bilinearComp V_h.subtypeL Q_h.subtypeL).ker, (z_h : V) ∈ b.ker) →
        ‖u - u_h‖ ≤ (1 + ‖a‖ / αh) * (1 + ‖b‖ / βh) * ‖u - v_h‖) := by
  have ha_h' : ∀ z_h ∈ b.discreteConstraintKer V_h Q_h, αh * ‖(z_h : V)‖ ^ 2 ≤ a z_h z_h := by
    rwa [ContinuousLinearMap.discreteConstraintKer_def]
  have hpr := ContinuousLinearMap.mixed_primal_error_le hu_eq hb_eq hu_h_mem hp_h_mem
    hu_h_eq hb_h_eq hαh ha_h' hb_h hv_h hq_h
  have hmu := ContinuousLinearMap.mixed_multiplier_error_le hu_eq hp_h_mem hu_h_eq hb_h hq_h
  refine ⟨hpr, hmu, ?_, fun hconf ↦ ContinuousLinearMap.mixed_primal_error_le_of_kernel_conforming
    hu_eq hb_eq hu_h_mem hp_h_mem hu_h_eq hb_h_eq hαh ha_h' hb_h
    (by rwa [ContinuousLinearMap.discreteConstraintKer_def]) hv_h⟩
  have haβ : 0 ≤ ‖a‖ / βh := div_nonneg (norm_nonneg a) hb_h.pos.le
  calc ‖p - p_h‖ ≤ (‖a‖ / βh) * ‖u - u_h‖ + (1 + ‖b‖ / βh) * ‖p - q_h‖ := hmu
    _ ≤ (‖a‖ / βh) * ((1 + ‖a‖ / αh) * (1 + ‖b‖ / βh) * ‖u - v_h‖ + (‖b‖ / αh) * ‖p - q_h‖) +
          (1 + ‖b‖ / βh) * ‖p - q_h‖ := by gcongr
    _ = _ := by simp only [div_eq_mul_inv]; ring

end MixedQuasiOptimal

/-! ### 2. Fortin Criterion, Hilbert Converse, and Stokes-Like Mixed Witnesses -/

section FortinCriterion

variable {V Q : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
  [SeminormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- **Fortin's Discrete Inf–Sup Transfer Theorem.** If `b.flip.SatisfiesInfSupWith β` and
`PiF : V →L[ℝ] V_h` satisfies `0 < C_F`, `‖PiF v‖ ≤ C_F * ‖v‖`, and
`b (PiF v).1 q_h.1 = b v q_h.1`, then the discrete form satisfies inf–sup with `β / C_F > 0`. -/
theorem fortinOperator_discreteInfSup_transfer
    {b : V →L[ℝ] Q →L[ℝ] ℝ} {β C_F : ℝ} (hb : b.flip.SatisfiesInfSupWith β)
    (V_h : Submodule ℝ V) (Q_h : Submodule ℝ Q)
    (PiF : V →L[ℝ] V_h) (hCF : 0 < C_F) (hPi_bound : ∀ v : V, ‖PiF v‖ ≤ C_F * ‖v‖)
    (hPi_comm : ∀ (v : V) (q_h : Q_h), b (PiF v).1 q_h.1 = b v q_h.1) :
    (b.bilinearComp V_h.subtypeL Q_h.subtypeL).flip.SatisfiesInfSupWith (β / C_F) := by
  let b_h := b.bilinearComp V_h.subtypeL Q_h.subtypeL
  rw [ContinuousLinearMap.satisfiesInfSupWith_iff]
  refine ⟨div_pos hb.pos hCF, fun q_h ↦ ?_⟩; rw [div_mul_eq_mul_div, div_le_iff₀ hCF]
  refine (hb.mul_norm_le q_h.1).trans
    ((b.flip q_h.1).opNorm_le_bound (mul_nonneg (norm_nonneg (b_h.flip q_h)) hCF.le) fun v ↦ ?_)
  calc ‖b.flip q_h.1 v‖ = ‖b_h.flip q_h (PiF v)‖ := by
        change ‖b v q_h.1‖ = _; rw [← hPi_comm v q_h]; rfl
    _ ≤ ‖b_h.flip q_h‖ * ‖PiF v‖ := (b_h.flip q_h).le_opNorm (PiF v)
    _ ≤ (‖b_h.flip q_h‖ * C_F) * ‖v‖ := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hPi_bound v) (norm_nonneg _)

end FortinCriterion

section FortinConverse

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- **Converse Fortin Operator Existence on Hilbert Spaces.** If `(V_h, Q_h)` satisfies the
discrete LBB condition with constant `β_h > 0`, there exists `PiF : V →L[ℝ] V_h` with
`‖PiF‖ ≤ ‖b‖ / β_h`, `‖PiF v‖ ≤ (‖b‖ / β_h) * ‖v‖`, and `b (PiF v).1 q_h.1 = b v q_h.1`. -/
theorem exists_fortinOperator_of_discreteInfSup
    {b : V →L[ℝ] Q →L[ℝ] ℝ} (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (Q_h : Submodule ℝ Q) [CompleteSpace Q_h] {β_h : ℝ}
    (hb_h : (b.bilinearComp V_h.subtypeL Q_h.subtypeL).flip.SatisfiesInfSupWith β_h) :
    ∃ PiF : V →L[ℝ] V_h, ‖PiF‖ ≤ ‖b‖ / β_h ∧ (∀ v : V, ‖PiF v‖ ≤ (‖b‖ / β_h) * ‖v‖) ∧
        (∀ (v : V) (q_h : Q_h), b (PiF v).1 q_h.1 = b v q_h.1) := by
  let b_h := b.bilinearComp V_h.subtypeL Q_h.subtypeL
  obtain ⟨R_h, hRh_norm, hRh_eq⟩ := exists_rightInverse_of_infSup b_h hb_h
  let G : V →L[ℝ] StrongDual ℝ Q_h := b.bilinearComp (ContinuousLinearMap.id ℝ V) Q_h.subtypeL
  have hG_norm : ‖G‖ ≤ ‖b‖ := G.opNorm_le_bound (norm_nonneg b) fun v ↦
    (G v).opNorm_le_bound (mul_nonneg (norm_nonneg b) (norm_nonneg v)) fun q_h ↦ by
      change ‖b v q_h.1‖ ≤ ‖b‖ * ‖v‖ * ‖q_h‖; rw [← Submodule.norm_coe]; exact b.le_opNorm₂ v q_h.1
  let PiF : V →L[ℝ] V_h := R_h.comp G
  have hPi_norm : ‖PiF‖ ≤ ‖b‖ / β_h := calc ‖PiF‖ ≤ ‖R_h‖ * ‖G‖ := R_h.opNorm_comp_le G
    _ ≤ β_h⁻¹ * ‖b‖ := mul_le_mul hRh_norm hG_norm (norm_nonneg G) (inv_nonneg.mpr hb_h.pos.le)
    _ = ‖b‖ / β_h := by rw [div_eq_mul_inv, mul_comm]
  exact ⟨PiF, hPi_norm,
    fun v ↦ (PiF.le_opNorm v).trans (mul_le_mul_of_nonneg_right hPi_norm (norm_nonneg v)),
    fun v q_h ↦ hRh_eq (G v) q_h⟩

/-- **Converse Fortin Projection Existence on Hilbert Spaces.** Adding an orthogonal projection
correction yields a Fortin projector `PiF : V →L[ℝ] V_h` fixing `V_h` with `‖PiF‖ ≤ 1 + ‖b‖ / β_h`.
-/
theorem exists_fortinProjection_of_discreteInfSup
    {b : V →L[ℝ] Q →L[ℝ] ℝ} (V_h : Submodule ℝ V) [CompleteSpace V_h]
    (Q_h : Submodule ℝ Q) [CompleteSpace Q_h] {β_h : ℝ}
    (hb_h : (b.bilinearComp V_h.subtypeL Q_h.subtypeL).flip.SatisfiesInfSupWith β_h) :
    ∃ PiF : V →L[ℝ] V_h, ‖PiF‖ ≤ 1 + ‖b‖ / β_h ∧ (∀ v_h : V_h, PiF v_h.1 = v_h) ∧
        (∀ (v : V) (q_h : Q_h), b (PiF v).1 q_h.1 = b v q_h.1) := by
  obtain ⟨Pi0, hPi0_norm, -, hPi0_comm⟩ := exists_fortinOperator_of_discreteInfSup V_h Q_h hb_h
  let P_h := V_h.orthogonalProjectionOnto
  let PiF := P_h + Pi0.comp (ContinuousLinearMap.id ℝ V - V_h.subtypeL.comp P_h)
  have hPi_bound (v : V) : ‖PiF v‖ ≤ (1 + ‖b‖ / β_h) * ‖v‖ := by
    have horth : ‖v - (P_h v : V)‖ ≤ ‖v‖ := by
      have hi : ⟪(P_h v : V), v - (P_h v : V)⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact Submodule.starProjection_inner_eq_zero v _ (P_h v).2
      have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_real hi; rw [add_sub_cancel] at hnorm
      nlinarith [norm_nonneg v, norm_nonneg (v - (P_h v : V)), sq_nonneg ‖(P_h v : V)‖]
    calc ‖PiF v‖ ≤ ‖P_h v‖ + ‖Pi0 (v - (P_h v : V))‖ := norm_add_le _ _
      _ ≤ ‖v‖ + ‖Pi0‖ * ‖v - (P_h v : V)‖ :=
          add_le_add (V_h.norm_orthogonalProjectionOnto_apply_le v) (Pi0.le_opNorm _)
      _ ≤ ‖v‖ + (‖b‖ / β_h) * ‖v‖ := by gcongr; exact div_nonneg (norm_nonneg b) hb_h.pos.le
      _ = (1 + ‖b‖ / β_h) * ‖v‖ := by ring
  refine ⟨PiF, PiF.opNorm_le_bound (by have := hb_h.pos; positivity) hPi_bound, fun v_h ↦ ?_,
    fun v q_h ↦ ?_⟩
  · have hp : P_h v_h.1 = v_h := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v_h
    change P_h v_h.1 + Pi0 (v_h.1 - (P_h v_h.1 : V)) = v_h; rw [hp, sub_self, map_zero, add_zero]
  · have hcomm := hPi0_comm (v - (P_h v : V)) q_h
    change b ((P_h v : V) + (Pi0 (v - (P_h v : V))).1) q_h.1 = b v q_h.1
    rw [map_add, add_apply, hcomm, map_sub, sub_apply]; ring

end FortinConverse

section StokesLikeWitnesses

/-- Viscous inner-product bilinear form `(u, v) ↦ ⟪u, v⟫_ℝ` on `EuclideanSpace ℝ (Fin 3)`. -/
def stokesLikeViscousForm :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := innerSL ℝ

/-- Definitional unfolding of `stokesLikeViscousForm`. -/
lemma stokesLikeViscousForm_def : stokesLikeViscousForm = (innerSL ℝ :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := by rfl

/-- Coordinate formula for `stokesLikeViscousForm`. -/
@[simp, grind =]
lemma stokesLikeViscousForm_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    stokesLikeViscousForm u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  change ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Discrete divergence constraint form `(v, q) ↦ (v 0 - v 1) * q 0 + (v 1 - v 2) * q 1`. -/
def stokesLikeDivForm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) - EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) - EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))

/-- Definitional unfolding of `stokesLikeDivForm`. -/
lemma stokesLikeDivForm_def : stokesLikeDivForm =
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) - EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) -
        EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) := by rfl

/-- Coordinate formula for `stokesLikeDivForm`. -/
@[simp, grind =]
lemma stokesLikeDivForm_apply (v : EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 2)) :
    stokesLikeDivForm v q = (v 0 - v 1) * q 0 + (v 1 - v 2) * q 1 := by simp [stokesLikeDivForm_def]

/-- Stable discrete velocity subspace `span {e₀, e₂}` inside `EuclideanSpace ℝ (Fin 3)`. -/
def stokesLikeStableVelSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℝ {EuclideanSpace.single (0 : Fin 3) 1, EuclideanSpace.single (2 : Fin 3) 1}

/-- Definitional unfolding of `stokesLikeStableVelSubspace`. -/
lemma stokesLikeStableVelSubspace_def : stokesLikeStableVelSubspace = Submodule.span ℝ
    {EuclideanSpace.single (0 : Fin 3) (1 : ℝ), EuclideanSpace.single (2 : Fin 3) (1 : ℝ)} := by
  rfl

/-- Unstable checkerboard-locked velocity subspace `span {e₀ + e₂, e₁}`. -/
def stokesLikeUnstableVelSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℝ {EuclideanSpace.single (0 : Fin 3) 1 + EuclideanSpace.single (2 : Fin 3) 1,
    EuclideanSpace.single (1 : Fin 3) 1}

/-- Definitional unfolding of `stokesLikeUnstableVelSubspace`. -/
lemma stokesLikeUnstableVelSubspace_def : stokesLikeUnstableVelSubspace = Submodule.span ℝ
    {EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + EuclideanSpace.single (2 : Fin 3) (1 : ℝ),
      EuclideanSpace.single (1 : Fin 3) (1 : ℝ)} := by rfl

private lemma mem_stokesLikeStableVelSubspace_of_eq_zero {v : EuclideanSpace ℝ (Fin 3)}
    (hv1 : v 1 = 0) : v ∈ stokesLikeStableVelSubspace := by
  have hv_eq : v = v 0 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      v 2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by ext i; fin_cases i <;> simp [hv1]
  rw [hv_eq, stokesLikeStableVelSubspace_def]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Explicit bounded Fortin operator `v ↦ (v 0 - v 1) • e₀ - (v 1 - v 2) • e₂`. -/
def stokesLikeFortinOp : EuclideanSpace ℝ (Fin 3) →L[ℝ] stokesLikeStableVelSubspace :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) - EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).smulRight
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) -
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) - EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).smulRight
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).codRestrict
    stokesLikeStableVelSubspace fun v ↦ mem_stokesLikeStableVelSubspace_of_eq_zero (by simp)

/-- Definitional unfolding of `stokesLikeFortinOp`. -/
lemma stokesLikeFortinOp_def (v : EuclideanSpace ℝ (Fin 3)) :
    (stokesLikeFortinOp v : EuclideanSpace ℝ (Fin 3)) =
      (v 0 - v 1) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) -
        (v 1 - v 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by rfl

/-- Zero-coordinate formula for `stokesLikeFortinOp`. -/
@[simp, grind =]
lemma stokesLikeFortinOp_apply_zero (v : EuclideanSpace ℝ (Fin 3)) :
    (stokesLikeFortinOp v : EuclideanSpace ℝ (Fin 3)) 0 = v 0 - v 1 := by
  simp [stokesLikeFortinOp_def]

/-- First-coordinate formula for `stokesLikeFortinOp`. -/
@[simp, grind =]
lemma stokesLikeFortinOp_apply_one (v : EuclideanSpace ℝ (Fin 3)) :
    (stokesLikeFortinOp v : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by simp [stokesLikeFortinOp_def]

/-- Second-coordinate formula for `stokesLikeFortinOp`. -/
@[simp, grind =]
lemma stokesLikeFortinOp_apply_two (v : EuclideanSpace ℝ (Fin 3)) :
    (stokesLikeFortinOp v : EuclideanSpace ℝ (Fin 3)) 2 = -(v 1 - v 2) := by
  simp [stokesLikeFortinOp_def]

/-- Continuous Stokes-like well-posedness on `EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 2)`.
-/
theorem stokesLike_continuous_wellPosed :
    stokesLikeDivForm.flip.SatisfiesInfSupWith 1 ∧ stokesLikeDivForm.ker ≠ ⊥ ∧
      (saddlePointBlockOp stokesLikeViscousForm stokesLikeDivForm).IsInvertible := by
  have hinf : stokesLikeDivForm.flip.SatisfiesInfSupWith 1 := by
    rw [ContinuousLinearMap.satisfiesInfSupWith_iff]; refine ⟨zero_lt_one, fun q ↦ ?_⟩; rw [one_mul]
    let v : EuclideanSpace ℝ (Fin 3) :=
      q 0 • EuclideanSpace.single (0 : Fin 3) 1 - q 1 • EuclideanSpace.single (2 : Fin 3) 1
    have hv_norm : ‖v‖ = ‖q‖ := by
      have hsq : ‖v‖ ^ 2 = ‖q‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
          Fin.sum_univ_two]; simp [v]
      nlinarith [norm_nonneg v, norm_nonneg q, sq_nonneg (‖v‖ - ‖q‖)]
    have hbv : stokesLikeDivForm v q = ‖q‖ ^ 2 := by
      rw [stokesLikeDivForm_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [v]; ring
    rcases eq_or_ne ‖q‖ 0 with hq0 | hq0
    · rw [hq0]; exact norm_nonneg _
    · have hqpos : 0 < ‖q‖ := lt_of_le_of_ne (norm_nonneg q) (Ne.symm hq0)
      have hbd : ‖q‖ ^ 2 ≤ ‖stokesLikeDivForm.flip q‖ * ‖q‖ := calc ‖q‖ ^ 2
        _ = ‖stokesLikeDivForm.flip q v‖ := by
            rw [ContinuousLinearMap.flip_apply, hbv, Real.norm_of_nonneg (sq_nonneg _)]
        _ ≤ ‖stokesLikeDivForm.flip q‖ * ‖v‖ := (stokesLikeDivForm.flip q).le_opNorm v
        _ = ‖stokesLikeDivForm.flip q‖ * ‖q‖ := by rw [hv_norm]
      nlinarith
  have hker : stokesLikeDivForm.ker ≠ ⊥ := fun hbot ↦ by
    let c : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) 1 +
      EuclideanSpace.single (1 : Fin 3) 1 + EuclideanSpace.single (2 : Fin 3) 1
    have hc : c ∈ stokesLikeDivForm.ker := by rw [LinearMap.mem_ker]; ext q; simp [c]
    rw [hbot, Submodule.mem_bot] at hc; exact absurd (by simp [hc] : c 0 = 0) (by simp [c])
  exact ⟨hinf, hker, (norm_saddlePointBlockOp_inverse_apply_le (α := 1) zero_lt_one (fun v _ ↦ by
    rw [one_mul, stokesLikeViscousForm_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    ring_nf; exact le_rfl) hinf 0 0).1⟩

/-- Positive discrete Stokes-like Fortin witness on `stokesLikeStableVelSubspace × ⊤`. -/
theorem stokesLike_fortin_stable_witness :
    (∀ v : EuclideanSpace ℝ (Fin 3), ‖stokesLikeFortinOp v‖ ≤ 2 * ‖v‖) ∧
      (∀ (v : EuclideanSpace ℝ (Fin 3)) (q_h : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))),
        stokesLikeDivForm (stokesLikeFortinOp v).1 q_h.1 = stokesLikeDivForm v q_h.1) ∧
      (stokesLikeDivForm.bilinearComp stokesLikeStableVelSubspace.subtypeL
        (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).subtypeL).flip.SatisfiesInfSupWith
        (1 / 2) ∧
      (saddlePointBlockOp
        (stokesLikeViscousForm.bilinearComp stokesLikeStableVelSubspace.subtypeL
          stokesLikeStableVelSubspace.subtypeL)
        (stokesLikeDivForm.bilinearComp stokesLikeStableVelSubspace.subtypeL
          (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))).subtypeL)).IsInvertible := by
  have hbound : ∀ v : EuclideanSpace ℝ (Fin 3), ‖stokesLikeFortinOp v‖ ≤ 2 * ‖v‖ := fun v ↦ by
    have hsq : ‖stokesLikeFortinOp v‖ ^ 2 ≤ (2 * ‖v‖) ^ 2 := by
      rw [← Submodule.norm_coe, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, mul_pow,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, stokesLikeFortinOp_apply_zero,
        stokesLikeFortinOp_apply_one, stokesLikeFortinOp_apply_two]
      nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1 + v 2), sq_nonneg (v 0), sq_nonneg (v 2)]
    nlinarith [norm_nonneg (stokesLikeFortinOp v), norm_nonneg v]
  have hcomm : ∀ (v : EuclideanSpace ℝ (Fin 3))
      (q_h : (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)))),
      stokesLikeDivForm (stokesLikeFortinOp v).1 q_h.1 = stokesLikeDivForm v q_h.1 := fun v q_h ↦ by
    rw [stokesLikeDivForm_apply, stokesLikeDivForm_apply, stokesLikeFortinOp_apply_zero,
      stokesLikeFortinOp_apply_one, stokesLikeFortinOp_apply_two]; ring
  have hinf := fortinOperator_discreteInfSup_transfer stokesLike_continuous_wellPosed.1
    stokesLikeStableVelSubspace ⊤ stokesLikeFortinOp two_pos hbound hcomm
  refine ⟨hbound, hcomm, hinf,
    (norm_saddlePointBlockOp_inverse_apply_le (α := 1) zero_lt_one (fun v _ ↦ by
      change 1 * ‖v‖ ^ 2 ≤ stokesLikeViscousForm v.1 v.1
      rw [one_mul, ← Submodule.norm_coe, stokesLikeViscousForm_apply,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; ring_nf; exact le_rfl) hinf 0 0).1⟩

/-- Negative spurious-mode checkerboard witness on `stokesLikeUnstableVelSubspace × ⊤`. -/
theorem stokesLike_spuriousMode_unstable_witness :
    let Q_h : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊤
    let b_h := stokesLikeDivForm.bilinearComp stokesLikeUnstableVelSubspace.subtypeL Q_h.subtypeL
    let a_h := stokesLikeViscousForm.bilinearComp stokesLikeUnstableVelSubspace.subtypeL
      stokesLikeUnstableVelSubspace.subtypeL
    let q_spurious : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) 1
    q_spurious ≠ 0 ∧
      (∀ v_h ∈ stokesLikeUnstableVelSubspace, stokesLikeDivForm v_h q_spurious = 0) ∧
      ¬ b_h.IsAdjointNondegenerate ∧ (∀ β : ℝ, ¬ b_h.flip.SatisfiesInfSupWith β) ∧
      ¬ (saddlePointBlockOp a_h b_h).IsInvertible ∧
      ¬ ∃ PiF : EuclideanSpace ℝ (Fin 3) →L[ℝ] stokesLikeUnstableVelSubspace,
          ∀ (v : EuclideanSpace ℝ (Fin 3)) (q_h : Q_h),
            stokesLikeDivForm (PiF v).1 q_h.1 = stokesLikeDivForm v q_h.1 := by
  intro Q_h b_h a_h q_spurious
  have hq_ne : q_spurious ≠ 0 :=
    fun h0 ↦ absurd (by simp [h0] : q_spurious 0 = 0) (by simp [q_spurious])
  have hsp : ∀ v_h ∈ stokesLikeUnstableVelSubspace, stokesLikeDivForm v_h q_spurious = 0 := by
    intro v_h hv_h; rw [stokesLikeUnstableVelSubspace_def] at hv_h
    have hsym : v_h 0 = v_h 2 := by
      induction hv_h using Submodule.span_induction with
      | mem x hx => rcases hx with rfl | rfl <;> simp
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul c x _ hx => simp [hx]
    have hq0 : q_spurious 0 = 1 := by simp [q_spurious]
    have hq1 : q_spurious 1 = 1 := by simp [q_spurious]
    rw [stokesLikeDivForm_apply, hq0, hq1, mul_one, mul_one]; linarith
  have hnot_nd : ¬ b_h.IsAdjointNondegenerate := fun hnd ↦ hq_ne <| congrArg Subtype.val <|
    (ContinuousLinearMap.isAdjointNondegenerate_iff.mp hnd) ⟨q_spurious, Submodule.mem_top⟩
      fun v_h ↦ hsp v_h.1 v_h.2
  have hnot_inf : ∀ β : ℝ, ¬ b_h.flip.SatisfiesInfSupWith β := fun β hβ ↦ hq_ne <|
    congrArg Subtype.val <| (Submodule.eq_bot_iff _).mp hβ.ker_eq_bot
      ⟨q_spurious, Submodule.mem_top⟩ (by ext v_h; exact hsp v_h.1 v_h.2)
  have hnot_inv : ¬ (saddlePointBlockOp a_h b_h).IsInvertible := fun hinv ↦ by
    obtain ⟨-, ⟨β, hβ⟩⟩ := (brezzi_saddlePoint_wellPosed_iff a_h b_h).mp hinv; exact hnot_inf β hβ
  have hnot_fortin : ¬ ∃ PiF : EuclideanSpace ℝ (Fin 3) →L[ℝ] stokesLikeUnstableVelSubspace,
      ∀ (v : EuclideanSpace ℝ (Fin 3)) (q_h : Q_h),
        stokesLikeDivForm (PiF v).1 q_h.1 = stokesLikeDivForm v q_h.1 := by
    rintro ⟨PiF, hcomm⟩; let v0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) 1
    have h1 := hcomm v0 ⟨q_spurious, Submodule.mem_top⟩; have h0 := hsp (PiF v0).1 (PiF v0).2
    have h2 : stokesLikeDivForm v0 q_spurious = 1 := by simp [v0, q_spurious]
    linarith
  exact ⟨hq_ne, hsp, hnot_nd, hnot_inf, hnot_inv, hnot_fortin⟩

end StokesLikeWitnesses

/-! ### 3. Strang's First and Second Variational Crime Lemmas -/

section StrangVariationalCrimes

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

private def clmToBilinLinear {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] (B : E →L[ℝ] F →L[ℝ] ℝ) : E →ₗ[ℝ] F →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y ↦ B x y) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

@[simp] private lemma clmToBilinLinear_apply {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →L[ℝ] F →L[ℝ] ℝ) (x : E) (y : F) : clmToBilinLinear B x y = B x y := by rfl

/-- Bilinear variational-crime residual `(a v_h) |_{V_h} - a_h v_h : StrongDual ℝ V_h`. -/
def bilinearCrimeResidual (a : W →L[ℝ] W →L[ℝ] ℝ) (V_h : Submodule ℝ W)
    (a_h : V_h →L[ℝ] V_h →L[ℝ] ℝ) (v_h : V_h) : StrongDual ℝ V_h :=
  (a v_h.1).comp V_h.subtypeL - a_h v_h

/-- Definitional unfolding of `bilinearCrimeResidual`. -/
lemma bilinearCrimeResidual_def (a : W →L[ℝ] W →L[ℝ] ℝ) (V_h : Submodule ℝ W)
    (a_h : V_h →L[ℝ] V_h →L[ℝ] ℝ) (v_h : V_h) :
    bilinearCrimeResidual a V_h a_h v_h = (a v_h.1).comp V_h.subtypeL - a_h v_h := by rfl

/-- Evaluation formula for `bilinearCrimeResidual`. -/
@[simp, grind =] lemma bilinearCrimeResidual_apply (a : W →L[ℝ] W →L[ℝ] ℝ) (V_h : Submodule ℝ W)
    (a_h : V_h →L[ℝ] V_h →L[ℝ] ℝ) (v_h w_h : V_h) :
    bilinearCrimeResidual a V_h a_h v_h w_h = a v_h.1 w_h.1 - a_h v_h w_h := by rfl

/-- Linear-functional variational-crime residual `ℓ |_{V_h} - ℓ_h : StrongDual ℝ V_h`. -/
def linearCrimeResidual (V_h : Submodule ℝ W) (ℓ : StrongDual ℝ W)
    (ℓ_h : StrongDual ℝ V_h) : StrongDual ℝ V_h := ℓ.comp V_h.subtypeL - ℓ_h

/-- Definitional unfolding of `linearCrimeResidual`. -/
lemma linearCrimeResidual_def (V_h : Submodule ℝ W) (ℓ : StrongDual ℝ W)
    (ℓ_h : StrongDual ℝ V_h) : linearCrimeResidual V_h ℓ ℓ_h = ℓ.comp V_h.subtypeL - ℓ_h := by rfl

/-- Evaluation formula for `linearCrimeResidual`. -/
@[simp, grind =] lemma linearCrimeResidual_apply (V_h : Submodule ℝ W) (ℓ : StrongDual ℝ W)
    (ℓ_h : StrongDual ℝ V_h) (w_h : V_h) :
    linearCrimeResidual V_h ℓ ℓ_h w_h = ℓ w_h.1 - ℓ_h w_h := by rfl

/-- **Strang's First Lemma (Conforming Variational Crime Error Bound).** -/
theorem strangFirstLemma_variationalCrime_error
    (a : W →L[ℝ] W →L[ℝ] ℝ) (ℓ : StrongDual ℝ W)
    (V_h : Submodule ℝ W) (a_h : V_h →L[ℝ] V_h →L[ℝ] ℝ) (ℓ_h : StrongDual ℝ V_h)
    {α_h : ℝ} (hα : 0 < α_h) (ha_h : ∀ w_h : V_h, α_h * ‖(w_h : W)‖ ^ 2 ≤ a_h w_h w_h)
    {u : W} (hu : ∀ w_h : V_h, a u w_h.1 = ℓ w_h.1)
    {u_h : V_h} (hu_h : ∀ w_h : V_h, a_h u_h w_h = ℓ_h w_h) (v_h : V_h) :
    ‖u - (u_h : W)‖ ≤ (1 + ‖a‖ / α_h) * ‖u - (v_h : W)‖ +
        (1 / α_h) * (‖bilinearCrimeResidual a V_h a_h v_h‖ + ‖linearCrimeResidual V_h ℓ ℓ_h‖) := by
  simpa only [one_div, inv_mul_eq_div] using LinearMap.norm_sub_le_strang_first
    (clmToBilinLinear a) ℓ.toLinearMap (clmToBilinLinear a_h) ℓ_h.toLinearMap (M := ‖a‖)
    (α_h := α_h) (δ_a := ‖bilinearCrimeResidual a V_h a_h v_h‖)
    (δ_ℓ := ‖linearCrimeResidual V_h ℓ ℓ_h‖) (norm_nonneg a)
    (fun v (z : V_h) ↦ by simpa [Real.norm_eq_abs] using a.le_opNorm₂ v z.1) hα ha_h hu hu_h v_h
    (norm_nonneg _) (fun z ↦ by
      simpa [Real.norm_eq_abs] using (bilinearCrimeResidual a V_h a_h v_h).le_opNorm z)
    (norm_nonneg _) (fun z ↦ by
      simpa [Real.norm_eq_abs] using (linearCrimeResidual V_h ℓ ℓ_h).le_opNorm z)

/-- Nonconforming consistency residual functional `(a_h u)|_{V_h} - ℓ_h : StrongDual ℝ V_h`. -/
def consistencyResidual (a_h : W →L[ℝ] W →L[ℝ] ℝ) (V_h : Submodule ℝ W)
    (ℓ_h : StrongDual ℝ V_h) (u : W) : StrongDual ℝ V_h := (a_h u).comp V_h.subtypeL - ℓ_h

/-- Definitional unfolding of `consistencyResidual`. -/
lemma consistencyResidual_def (a_h : W →L[ℝ] W →L[ℝ] ℝ) (V_h : Submodule ℝ W)
    (ℓ_h : StrongDual ℝ V_h) (u : W) :
    consistencyResidual a_h V_h ℓ_h u = (a_h u).comp V_h.subtypeL - ℓ_h := by rfl

/-- Evaluation formula for `consistencyResidual`. -/
@[simp, grind =] lemma consistencyResidual_apply (a_h : W →L[ℝ] W →L[ℝ] ℝ) (V_h : Submodule ℝ W)
    (ℓ_h : StrongDual ℝ V_h) (u : W) (w_h : V_h) :
    consistencyResidual a_h V_h ℓ_h u w_h = a_h u w_h.1 - ℓ_h w_h := by rfl

/-- **Strang's Second Lemma (Berger–Scott–Strang Nonconforming Error Bound).** -/
theorem strangSecondLemma_nonconforming_error
    (a_h : W →L[ℝ] W →L[ℝ] ℝ) (V_h : Submodule ℝ W) (ℓ_h : StrongDual ℝ V_h)
    {α_h : ℝ} (hα : 0 < α_h) (ha_h : ∀ w_h : V_h, α_h * ‖(w_h : W)‖ ^ 2 ≤ a_h w_h.1 w_h.1)
    {u : W} {u_h : V_h} (hu_h : ∀ w_h : V_h, a_h u_h.1 w_h.1 = ℓ_h w_h) (v_h : V_h) :
    ‖u - (u_h : W)‖ ≤
      (1 + ‖a_h‖ / α_h) * ‖u - (v_h : W)‖ + (1 / α_h) * ‖consistencyResidual a_h V_h ℓ_h u‖ := by
  simpa only [one_div, inv_mul_eq_div] using LinearMap.norm_sub_le_strang_second
    (clmToBilinLinear a_h) ℓ_h.toLinearMap (M := ‖a_h‖) (α_h := α_h)
    (δ_nc := ‖consistencyResidual a_h V_h ℓ_h u‖) hα ha_h (norm_nonneg a_h)
    (fun (w z : V_h) ↦ by simpa [Real.norm_eq_abs] using a_h.le_opNorm₂ (u - w.1) z.1) hu_h
    (norm_nonneg _) (fun z ↦ by
      simpa [Real.norm_eq_abs] using (consistencyResidual a_h V_h ℓ_h u).le_opNorm z) v_h

end StrangVariationalCrimes

section NonconformingWitness

/-- Concrete broken-like bilinear form `(x, y) ↦ x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * x 1 * y 1`
on `EuclideanSpace ℝ (Fin 2)`. -/
def nonconformingBilinWitness :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
    (2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)))

/-- Definitional unfolding of `nonconformingBilinWitness`. -/
lemma nonconformingBilinWitness_def : nonconformingBilinWitness =
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
      (2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) := by rfl

/-- Coordinate formula for `nonconformingBilinWitness`. -/
@[simp, grind =] lemma nonconformingBilinWitness_apply (x y : EuclideanSpace ℝ (Fin 2)) :
    nonconformingBilinWitness x y = x 0 * y 0 + x 0 * y 1 + x 1 * y 0 + 2 * (x 1 * y 1) := by
  simp only [nonconformingBilinWitness_def, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, smul_eq_mul]

/-- Concrete nonconforming subspace `span {e₀}` in `EuclideanSpace ℝ (Fin 2)`. -/
def nonconformingSubspaceWitness : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ)

/-- Definitional unfolding of `nonconformingSubspaceWitness`. -/
lemma nonconformingSubspaceWitness_def :
    nonconformingSubspaceWitness = ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by rfl

/-- Discrete linear functional `w_h ↦ 2 * w_h 0` on `nonconformingSubspaceWitness`. -/
def nonconformingRhsWitness : StrongDual ℝ nonconformingSubspaceWitness :=
  (2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp nonconformingSubspaceWitness.subtypeL)

/-- Definitional unfolding of `nonconformingRhsWitness`. -/
lemma nonconformingRhsWitness_def : nonconformingRhsWitness =
    (2 : ℝ) • ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp
      nonconformingSubspaceWitness.subtypeL) := by rfl

/-- Evaluation formula for `nonconformingRhsWitness`. -/
@[simp, grind =] lemma nonconformingRhsWitness_apply (w_h : nonconformingSubspaceWitness) :
    nonconformingRhsWitness w_h = 2 * w_h.1 0 := by simp [nonconformingRhsWitness_def]

/-- **Concrete Nonconforming Witness with Strictly Positive Consistency Residual.** -/
theorem nonconforming_strangSecond_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    u ∉ nonconformingSubspaceWitness ∧
      ∃ u_h : nonconformingSubspaceWitness, (u_h : EuclideanSpace ℝ (Fin 2)) = 2 • e₀ ∧
        (∀ w_h : nonconformingSubspaceWitness,
          1 * ‖(w_h : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ nonconformingBilinWitness w_h.1 w_h.1) ∧
        (∀ w_h : nonconformingSubspaceWitness,
          nonconformingBilinWitness u_h.1 w_h.1 = nonconformingRhsWitness w_h) ∧
        ‖consistencyResidual nonconformingBilinWitness nonconformingSubspaceWitness
          nonconformingRhsWitness u‖ = 1 ∧
        0 < ‖consistencyResidual nonconformingBilinWitness nonconformingSubspaceWitness
          nonconformingRhsWitness u‖ ∧
        ‖u - 0‖ < ‖u - (u_h : EuclideanSpace ℝ (Fin 2))‖ ∧
        ‖u - (u_h : EuclideanSpace ℝ (Fin 2))‖ ≤
          (1 + ‖nonconformingBilinWitness‖ / 1) * ‖u - (0 : nonconformingSubspaceWitness).1‖ +
            (1 / 1) * ‖consistencyResidual nonconformingBilinWitness nonconformingSubspaceWitness
              nonconformingRhsWitness u‖ := by
  intro e₀ u
  have he₀ : e₀ ∈ nonconformingSubspaceWitness :=
    nonconformingSubspaceWitness_def ▸ Submodule.subset_span rfl
  let u_h : nonconformingSubspaceWitness := ⟨(2 : ℝ) • e₀, Submodule.smul_mem _ (2 : ℝ) he₀⟩
  have hu_not_mem : u ∉ nonconformingSubspaceWitness := fun hu ↦ by
    rw [nonconformingSubspaceWitness_def] at hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, hc⟩
    exact absurd (congrFun (congrArg WithLp.ofLp hc) 1) (by simp [u])
  have hw1 (w_h : nonconformingSubspaceWitness) : w_h.1 1 = 0 := by
    have hw' : w_h.1 ∈ ℝ ∙ e₀ := nonconformingSubspaceWitness_def ▸ w_h.2
    rcases Submodule.mem_span_singleton.mp hw' with ⟨c, hc⟩
    simpa [e₀] using (congrFun (congrArg WithLp.ofLp hc) 1).symm
  have ha_h (w_h : nonconformingSubspaceWitness) :
      1 * ‖(w_h : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≤ nonconformingBilinWitness w_h.1 w_h.1 := by
    rw [one_mul, nonconformingBilinWitness_apply, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, hw1 w_h]; ring_nf; exact le_rfl
  have hu_h (w_h : nonconformingSubspaceWitness) :
      nonconformingBilinWitness u_h.1 w_h.1 = nonconformingRhsWitness w_h := by
    rw [nonconformingBilinWitness_apply, nonconformingRhsWitness_apply, hw1 w_h]; simp [u_h, e₀]
  have hcons : ‖consistencyResidual nonconformingBilinWitness nonconformingSubspaceWitness
      nonconformingRhsWitness u‖ = 1 := by
    let res := consistencyResidual nonconformingBilinWitness nonconformingSubspaceWitness
      nonconformingRhsWitness u
    have hres (w_h : nonconformingSubspaceWitness) : res w_h = -w_h.1 0 := by
      rw [consistencyResidual_apply, nonconformingBilinWitness_apply, nonconformingRhsWitness_apply,
        hw1 w_h]; simp [u]; ring
    refine le_antisymm (res.opNorm_le_bound zero_le_one fun w_h ↦ ?_) ?_
    · rw [hres w_h, Real.norm_eq_abs, abs_neg, one_mul, ← Submodule.norm_coe]
      have hsq : |w_h.1 0| ^ 2 ≤ ‖w_h.1‖ ^ 2 := by
        rw [sq_abs, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_two]; nlinarith [sq_nonneg (w_h.1 1)]
      nlinarith [abs_nonneg (w_h.1 0), norm_nonneg w_h.1]
    · let e₀h : nonconformingSubspaceWitness := ⟨e₀, he₀⟩
      have he₀n : ‖e₀h‖ = 1 := by
        have hsq : ‖e₀h‖ ^ 2 = 1 := by
          rw [← Submodule.norm_coe, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [e₀h,
            e₀]
        nlinarith [norm_nonneg e₀h]
      simpa [he₀n] using (calc (1 : ℝ) = ‖res e₀h‖ := by simp [hres e₀h, e₀h, e₀]
        _ ≤ ‖res‖ * ‖e₀h‖ := res.le_opNorm e₀h)
  have hlt : ‖u - 0‖ < ‖u - (u_h : EuclideanSpace ℝ (Fin 2))‖ := by
    have h1 : ‖u - 0‖ ^ 2 = 1 := by
      rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [u]
    have h2 : ‖u - (u_h : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 5 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [u, u_h, e₀]; norm_num
    nlinarith [norm_nonneg (u - 0), norm_nonneg (u - (u_h : EuclideanSpace ℝ (Fin 2)))]
  exact ⟨hu_not_mem, u_h, (by ext i; simp [u_h]), ha_h, hu_h, hcons, by linarith, hlt,
    strangSecondLemma_nonconforming_error (u := u) nonconformingBilinWitness
      nonconformingSubspaceWitness nonconformingRhsWitness zero_lt_one ha_h hu_h 0⟩

end NonconformingWitness

/-! ### 4. SIPG Discrete Coercivity, Broken-Energy Error, Aubin–Nitsche L² Error, and Sharpness -/

section SIPGErrorAndDuality

/-- Extended regularity-augmented squared DG norm
`sipgExtendedEnergySq gradSq jumpSq regSq v = sipgEnergySq gradSq jumpSq v + regSq v`. -/
def sipgExtendedEnergySq {W : Type*} (gradSq jumpSq regSq : W → ℝ) (v : W) : ℝ :=
  sipgEnergySq gradSq jumpSq v + regSq v

/-- Definitional unfolding of `sipgExtendedEnergySq`. -/
lemma sipgExtendedEnergySq_def {W : Type*} (gradSq jumpSq regSq : W → ℝ) (v : W) :
    sipgExtendedEnergySq gradSq jumpSq regSq v = sipgEnergySq gradSq jumpSq v + regSq v := by rfl

/-- Nonnegativity of `sipgExtendedEnergySq` when all three quadratic components are nonnegative. -/
lemma sipgExtendedEnergySq_nonneg {W : Type*} {gradSq jumpSq regSq : W → ℝ}
    (hgrad : ∀ v, 0 ≤ gradSq v) (hjump : ∀ v, 0 ≤ jumpSq v) (hreg : ∀ v, 0 ≤ regSq v)
    (v : W) : 0 ≤ sipgExtendedEnergySq gradSq jumpSq regSq v :=
  add_nonneg (sipgEnergySq_nonneg hgrad hjump v) (hreg v)

private lemma sipgBilinear_sub_left {W : Type*} [AddCommGroup W] [Module ℝ W]
    (aHat flux jump : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (γ : ℝ) (x y z : W) :
    sipgBilinear (aHat · ·) (flux · ·) (jump · ·) γ (x - y) z =
      sipgBilinear (aHat · ·) (flux · ·) (jump · ·) γ x z -
      sipgBilinear (aHat · ·) (flux · ·) (jump · ·) γ y z := by
  simp only [sipgBilinear_def, map_sub, LinearMap.sub_apply]; ring

private lemma sipgBilinear_sub_right {W : Type*} [AddCommGroup W] [Module ℝ W]
    (aHat flux jump : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (γ : ℝ) (x y z : W) :
    sipgBilinear (aHat · ·) (flux · ·) (jump · ·) γ x (y - z) =
      sipgBilinear (aHat · ·) (flux · ·) (jump · ·) γ x y -
      sipgBilinear (aHat · ·) (flux · ·) (jump · ·) γ x z := by
  simp only [sipgBilinear_def, map_sub, LinearMap.sub_apply]; ring

/-- **Discrete SIPG Coercivity on `V_h`.** Under `γ ≥ 2 * C_tr ^ 2 / c₁ + c₁ / 2`, the symmetric
interior-penalty bilinear form satisfies `(c₁ / 2) * sipgEnergySq gradSq jumpSq w_h ≤
sipgBilinear aHat flux jump γ w_h w_h` for all `w_h ∈ V_h`. -/
theorem sipgPoisson_discrete_coercive
    {W : Type*} [AddCommGroup W] [Module ℝ W] (V_h : Submodule ℝ W)
    (aHat flux jump : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (gradSq jumpSq : W → ℝ) {c₁ C_tr γ : ℝ} (hc₁ : 0 < c₁)
    (hgrad_nn : ∀ w_h ∈ V_h, 0 ≤ gradSq w_h) (hjump_nn : ∀ w_h ∈ V_h, 0 ≤ jumpSq w_h)
    (haHat_coer : ∀ w_h ∈ V_h, c₁ * gradSq w_h ≤ aHat w_h w_h)
    (hjump_diag : ∀ w_h ∈ V_h, jump w_h w_h = jumpSq w_h)
    (hflux_disc : ∀ u_h ∈ V_h, ∀ w_h ∈ V_h,
      |flux u_h w_h| ≤ C_tr * Real.sqrt (gradSq u_h) * Real.sqrt (jumpSq w_h))
    (hγ : 2 * C_tr ^ 2 / c₁ + c₁ / 2 ≤ γ) :
    ∀ w_h ∈ V_h, (c₁ / 2) * sipgEnergySq gradSq jumpSq w_h ≤
      sipgBilinear (aHat · ·) (flux · ·) (jump · ·) γ w_h w_h :=
  fun w_h hw_h ↦ sipgBilinear_coercive (V := V_h)
    (aHat := fun x y ↦ aHat x.1 y.1) (flux := fun x y ↦ flux x.1 y.1)
    (jump := fun x y ↦ jump x.1 y.1) (gradSq := fun x ↦ gradSq x.1)
    (jumpSq := fun x ↦ jumpSq x.1) hc₁ (fun x ↦ hgrad_nn x.1 x.2)
    (fun x ↦ hjump_nn x.1 x.2) (fun x ↦ haHat_coer x.1 x.2)
    (fun x ↦ hjump_diag x.1 x.2) (fun x y ↦ hflux_disc x.1 x.2 y.1 y.2) hγ ⟨w_h, hw_h⟩

/-- **Existence and Uniqueness of Discrete SIPG Solutions on Complete / Finite-Dimensional
Subspaces.** -/
theorem sipgPoisson_existsUnique_solution
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (V_h : Submodule ℝ W) [CompleteSpace V_h]
    (aHat flux jump : W →L[ℝ] W →L[ℝ] ℝ) (gradSq jumpSq : W → ℝ)
    {c₁ C_tr c_E γ : ℝ} (hc₁ : 0 < c₁) (hcE : 0 < c_E)
    (hgrad_nn : ∀ w_h ∈ V_h, 0 ≤ gradSq w_h) (hjump_nn : ∀ w_h ∈ V_h, 0 ≤ jumpSq w_h)
    (haHat_coer : ∀ w_h ∈ V_h, c₁ * gradSq w_h ≤ aHat w_h w_h)
    (hjump_diag : ∀ w_h ∈ V_h, jump w_h w_h = jumpSq w_h)
    (hflux_disc : ∀ u_h ∈ V_h, ∀ w_h ∈ V_h,
      |flux u_h w_h| ≤ C_tr * Real.sqrt (gradSq u_h) * Real.sqrt (jumpSq w_h))
    (hnorm_equiv : ∀ w_h : V_h, c_E * ‖w_h‖ ^ 2 ≤ sipgEnergySq gradSq jumpSq w_h.1)
    (hγ : 2 * C_tr ^ 2 / c₁ + c₁ / 2 ≤ γ) (ℓ : StrongDual ℝ V_h) :
    ∃! u_h : V_h, ∀ w_h : V_h,
      sipgBilinear (aHat · ·) (flux · ·) (jump · ·) γ u_h.1 w_h.1 = ℓ w_h := by
  let B_h : V_h →L[ℝ] V_h →L[ℝ] ℝ := aHat.bilinearComp V_h.subtypeL V_h.subtypeL -
    flux.bilinearComp V_h.subtypeL V_h.subtypeL - flux.flip.bilinearComp V_h.subtypeL V_h.subtypeL +
    γ • jump.bilinearComp V_h.subtypeL V_h.subtypeL
  have hB (u_h w_h : V_h) :
      B_h u_h w_h = sipgBilinear (aHat · ·) (flux · ·) (jump · ·) γ u_h.1 w_h.1 := by
    simp [B_h, sipgBilinear_def]
  have hcoer : IsCoercive B_h := ⟨(c₁ / 2) * c_E, by positivity, fun w_h ↦ by
    have hc1 := sipgPoisson_discrete_coercive V_h (clmToBilinLinear aHat)
      (clmToBilinLinear flux) (clmToBilinLinear jump) gradSq jumpSq hc₁ hgrad_nn hjump_nn
      haHat_coer hjump_diag hflux_disc hγ w_h.1 w_h.2
    change (c₁ / 2) * sipgEnergySq gradSq jumpSq w_h.1 ≤ B_h w_h w_h at *
    nlinarith [sq ‖w_h‖, mul_le_mul_of_nonneg_left (hnorm_equiv w_h) (by positivity : 0 ≤ c₁ / 2)]⟩
  simpa only [hB] using hcoer.existsUnique_forall_eq ℓ

private lemma sipg_galerkin_diff_energy_le {W : Type*} [AddCommGroup W] [Module ℝ W]
    (V_h : Submodule ℝ W) (aHat flux jump : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (gradSq jumpSq : W → ℝ)
    {c₁ C_rhs γ : ℝ} (hc₁ : 0 < c₁) (hC : 0 ≤ C_rhs)
    (hgrad_nn : ∀ v : W, 0 ≤ gradSq v) (hjump_nn : ∀ v : W, 0 ≤ jumpSq v)
    (hcoer : ∀ w_h ∈ V_h, (c₁ / 2) * sipgEnergySq gradSq jumpSq w_h ≤
      sipgBilinear (aHat · ·) (flux · ·) (jump · ·) γ w_h w_h)
    {u : W} {u_h v_h : V_h}
    (hgal : ∀ w_h : V_h, sipgBilinear (aHat · ·) (flux · ·) (jump · ·) γ (u - u_h.1) w_h.1 = 0)
    (hB_bound : |sipgBilinear (aHat · ·) (flux · ·) (jump · ·) γ (u - v_h.1) (v_h - u_h).1| ≤
      C_rhs * Real.sqrt (sipgEnergySq gradSq jumpSq (v_h - u_h).1)) :
    Real.sqrt (sipgEnergySq gradSq jumpSq (v_h - u_h).1) ≤ 2 * C_rhs / c₁ := by
  let B := sipgBilinear (aHat · ·) (flux · ·) (jump · ·) γ; let e_h : V_h := v_h - u_h
  set E_w := Real.sqrt (sipgEnergySq gradSq jumpSq e_h.1)
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (sipgEnergySq gradSq jumpSq e_h.1)) with h0 | hpos
  · change 0 = E_w at h0; rw [← h0]; positivity
  · have hB_sub : B e_h.1 e_h.1 = B (u - u_h.1) e_h.1 - B (u - v_h.1) e_h.1 := by
      have hs : e_h.1 = (u - u_h.1) - (u - v_h.1) := by
        change v_h.1 - u_h.1 = (u - u_h.1) - (u - v_h.1); abel
      rw [hs]; exact sipgBilinear_sub_left aHat flux jump γ _ _ _
    have hgal_B : B (u - u_h.1) e_h.1 = 0 := hgal e_h
    have hle : (c₁ / 2) * (E_w * E_w) ≤ C_rhs * E_w := calc
      (c₁ / 2) * (E_w * E_w) = (c₁ / 2) * sipgEnergySq gradSq jumpSq e_h.1 := by
          rw [Real.mul_self_sqrt (sipgEnergySq_nonneg hgrad_nn hjump_nn e_h.1)]
      _ ≤ B e_h.1 e_h.1 := hcoer e_h.1 e_h.2
      _ = -B (u - v_h.1) e_h.1 := by rw [hB_sub, hgal_B, zero_sub]
      _ ≤ C_rhs * E_w := (neg_le_abs _).trans hB_bound
    have hlin : (c₁ / 2) * E_w ≤ C_rhs := le_of_mul_le_mul_right (by rw [mul_assoc]; exact hle) hpos
    rw [← le_div_iff₀' (half_pos hc₁)] at hlin; exact hlin.trans_eq (by ring)

/-- **SIPG Coercivity and Quasi-Optimal Broken-Energy Error Bound.** -/
theorem sipgPoisson_coercivity_energyError
    {W : Type*} [AddCommGroup W] [Module ℝ W] (V_h : Submodule ℝ W)
    (aHat flux jump : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (gradSq jumpSq normStar : W → ℝ)
    {c₁ c₂ C_tr C_star γ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hC : 0 ≤ C_tr) (hCs : 0 ≤ C_star)
    (hgrad_nn : ∀ v : W, 0 ≤ gradSq v) (hjump_nn : ∀ v : W, 0 ≤ jumpSq v)
    (hE_tri : ∀ x y : W, Real.sqrt (sipgEnergySq gradSq jumpSq (x + y)) ≤
      Real.sqrt (sipgEnergySq gradSq jumpSq x) + Real.sqrt (sipgEnergySq gradSq jumpSq y))
    (hstar_dom : ∀ v : W, Real.sqrt (sipgEnergySq gradSq jumpSq v) ≤ normStar v)
    (haHat_coer : ∀ w_h ∈ V_h, c₁ * gradSq w_h ≤ aHat w_h w_h)
    (hjump_diag : ∀ w_h ∈ V_h, jump w_h w_h = jumpSq w_h)
    (hflux_disc : ∀ u_h ∈ V_h, ∀ w_h ∈ V_h,
      |flux u_h w_h| ≤ C_tr * Real.sqrt (gradSq u_h) * Real.sqrt (jumpSq w_h))
    (haHat_cont : ∀ (z w_h : W), w_h ∈ V_h →
      |aHat z w_h| ≤ c₂ * Real.sqrt (gradSq z) * Real.sqrt (gradSq w_h))
    (hflux_star : ∀ (z w_h : W), w_h ∈ V_h →
      |flux z w_h| ≤ C_star * normStar z * Real.sqrt (jumpSq w_h))
    (hflux_right : ∀ (w_h : W), w_h ∈ V_h → ∀ (z : W),
      |flux w_h z| ≤ C_tr * Real.sqrt (gradSq w_h) * Real.sqrt (jumpSq z))
    (hjump_cont : ∀ (z w_h : W), w_h ∈ V_h →
      |jump z w_h| ≤ Real.sqrt (jumpSq z) * Real.sqrt (jumpSq w_h))
    (hγ : 2 * C_tr ^ 2 / c₁ + c₁ / 2 ≤ γ) {ℓ : V_h → ℝ} {u : W}
    (hu_cons : ∀ w_h : V_h, sipgBilinear (aHat · ·) (flux · ·) (jump · ·) γ u w_h.1 = ℓ w_h)
    {u_h : V_h}
    (hu_h : ∀ w_h : V_h, sipgBilinear (aHat · ·) (flux · ·) (jump · ·) γ u_h.1 w_h.1 = ℓ w_h)
    (v_h : V_h) :
    (∀ w_h ∈ V_h, (c₁ / 2) * sipgEnergySq gradSq jumpSq w_h ≤
        sipgBilinear (aHat · ·) (flux · ·) (jump · ·) γ w_h w_h) ∧
      Real.sqrt (sipgEnergySq gradSq jumpSq (u - u_h.1)) ≤
        (1 + 2 * (c₂ + C_star + C_tr + |γ|) / c₁) * normStar (u - v_h.1) := by
  have hcoer := sipgPoisson_discrete_coercive V_h aHat flux jump gradSq jumpSq hc₁
    (fun w_h _ ↦ hgrad_nn w_h) (fun w_h _ ↦ hjump_nn w_h) haHat_coer hjump_diag hflux_disc hγ
  refine ⟨hcoer, ?_⟩
  let B := sipgBilinear (aHat · ·) (flux · ·) (jump · ·) γ; let e_h : V_h := v_h - u_h
  have hgal (w_h : V_h) : B (u - u_h.1) w_h.1 = 0 := by
    change sipgBilinear _ _ _ _ _ _ = 0; rw [sipgBilinear_sub_left, hu_cons w_h, hu_h w_h, sub_self]
  set z : W := u - v_h.1; set E_w := Real.sqrt (sipgEnergySq gradSq jumpSq e_h.1)
  have hEz : Real.sqrt (sipgEnergySq gradSq jumpSq z) ≤ normStar z := hstar_dom z
  have hN : 0 ≤ normStar z := (Real.sqrt_nonneg _).trans hEz
  have hGz : Real.sqrt (gradSq z) ≤ normStar z :=
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (hjump_nn z))).trans hEz
  have hJz : Real.sqrt (jumpSq z) ≤ normStar z :=
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (hgrad_nn z))).trans hEz
  have hGw : Real.sqrt (gradSq e_h.1) ≤ E_w :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_right (hjump_nn e_h.1))
  have hJw : Real.sqrt (jumpSq e_h.1) ≤ E_w :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (hgrad_nn e_h.1))
  have h1 : |aHat z e_h.1| ≤ c₂ * normStar z * E_w := by
    have := mul_le_mul hGz hGw (Real.sqrt_nonneg _) hN; nlinarith [haHat_cont z e_h.1 e_h.2]
  have h2 : |flux z e_h.1| ≤ C_star * normStar z * E_w := by
    have := mul_le_mul_of_nonneg_left hJw (mul_nonneg hCs hN); nlinarith [hflux_star z e_h.1 e_h.2]
  have h3 : |flux e_h.1 z| ≤ C_tr * normStar z * E_w := by
    have := mul_le_mul hGw hJz (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith [hflux_right e_h.1 e_h.2 z]
  have h4 : |γ * jump z e_h.1| ≤ |γ| * normStar z * E_w := by
    rw [abs_mul]; have := (hjump_cont z e_h.1 e_h.2).trans (mul_le_mul hJz hJw (Real.sqrt_nonneg _)
      hN); nlinarith [abs_nonneg γ]
  have hB : |B z e_h.1| ≤ ((c₂ + C_star + C_tr + |γ|) * normStar z) * E_w := by
    change |sipgBilinear _ _ _ _ _ _| ≤ _; rw [sipgBilinear_def]
    linarith [abs_add_le (aHat z e_h.1 - flux z e_h.1 - flux e_h.1 z) (γ * jump z e_h.1),
      abs_sub (aHat z e_h.1 - flux z e_h.1) (flux e_h.1 z), abs_sub (aHat z e_h.1) (flux z e_h.1)]
  have hEw := sipg_galerkin_diff_energy_le V_h aHat flux jump gradSq jumpSq hc₁ (by positivity)
    hgrad_nn hjump_nn hcoer hgal hB
  have hsum : u - u_h.1 = z + e_h.1 := by change u - u_h.1 = (u - v_h.1) + (v_h.1 - u_h.1); abel
  calc Real.sqrt (sipgEnergySq gradSq jumpSq (u - u_h.1))
      ≤ Real.sqrt (sipgEnergySq gradSq jumpSq z) + E_w := by rw [hsum]; exact hE_tri z e_h.1
    _ ≤ normStar z + 2 * ((c₂ + C_star + C_tr + |γ|) * normStar z) / c₁ := add_le_add hEz hEw
    _ = (1 + 2 * (c₂ + C_star + C_tr + |γ|) / c₁) * normStar z := by ring

/-- **Aubin–Nitsche `L²` Duality Error Bound for SIPG.** -/
theorem sipg_aubinNitsche_l2Error
    {W H : Type*} [AddCommGroup W] [Module ℝ W]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ι : W →ₗ[ℝ] H) (V_h : Submodule ℝ W)
    (aHat flux jump : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (gradSq jumpSq regSq : W → ℝ)
    {c₁ c₂ C_tr C_star γ κ σ_h : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hCs : 0 ≤ C_star) (hκ : 0 ≤ κ) (hσ : 0 ≤ σ_h)
    (hgrad_nn : ∀ v : W, 0 ≤ gradSq v) (hjump_nn : ∀ v : W, 0 ≤ jumpSq v)
    (hreg_nn : ∀ v : W, 0 ≤ regSq v)
    (hExt_tri : ∀ x y : W, Real.sqrt (sipgExtendedEnergySq gradSq jumpSq regSq (x + y)) ≤
      Real.sqrt (sipgExtendedEnergySq gradSq jumpSq regSq x) +
        Real.sqrt (sipgExtendedEnergySq gradSq jumpSq regSq y))
    (haHat_coer : ∀ w_h ∈ V_h, c₁ * gradSq w_h ≤ aHat w_h w_h)
    (hjump_diag : ∀ w_h ∈ V_h, jump w_h w_h = jumpSq w_h)
    (hflux_disc : ∀ u_h ∈ V_h, ∀ w_h ∈ V_h,
      |flux u_h w_h| ≤ C_tr * Real.sqrt (gradSq u_h) * Real.sqrt (jumpSq w_h))
    (hreg_vh : ∀ w_h ∈ V_h,
      sipgExtendedEnergySq gradSq jumpSq regSq w_h ≤ (1 + κ) * sipgEnergySq gradSq jumpSq w_h)
    (haHat_cont : ∀ u v : W,
      |aHat u v| ≤ c₂ * Real.sqrt (gradSq u + regSq u) * Real.sqrt (gradSq v + regSq v))
    (hflux_cont : ∀ u v : W,
      |flux u v| ≤ C_star * Real.sqrt (gradSq u + regSq u) * Real.sqrt (jumpSq v))
    (hjump_cont : ∀ u v : W, |jump u v| ≤ Real.sqrt (jumpSq u) * Real.sqrt (jumpSq v))
    (hγ : 2 * C_tr ^ 2 / c₁ + c₁ / 2 ≤ γ) {ℓ : V_h → ℝ} {u : W}
    (hu_cons : ∀ w_h : V_h, sipgBilinear (aHat · ·) (flux · ·) (jump · ·) γ u w_h.1 = ℓ w_h)
    {u_h : V_h}
    (hu_h : ∀ w_h : V_h, sipgBilinear (aHat · ·) (flux · ·) (jump · ·) γ u_h.1 w_h.1 = ℓ w_h)
    {ψ : W} {ψ_h : V_h}
    (hψ_adj : ∀ w : W,
      sipgBilinear (aHat · ·) (flux · ·) (jump · ·) γ w ψ = ⟪ι (u - u_h.1), ι w⟫_ℝ)
    (hψ_approx : Real.sqrt (sipgExtendedEnergySq gradSq jumpSq regSq (ψ - ψ_h.1)) ≤
      σ_h * ‖ι (u - u_h.1)‖)
    (v_h : V_h) :
    ‖ι (u - u_h.1)‖ ≤
        (c₂ + 2 * C_star + |γ|) * σ_h *
          Real.sqrt (sipgExtendedEnergySq gradSq jumpSq regSq (u - u_h.1)) ∧
      ‖ι (u - u_h.1)‖ ≤
        (c₂ + 2 * C_star + |γ|) *
          (1 + (1 + κ) * (2 * (c₂ + 2 * C_star + |γ|) / c₁)) *
          σ_h * Real.sqrt (sipgExtendedEnergySq gradSq jumpSq regSq (u - v_h.1)) := by
  let B := sipgBilinear (aHat · ·) (flux · ·) (jump · ·) γ
  let N := fun x : W ↦ Real.sqrt (sipgExtendedEnergySq gradSq jumpSq regSq x)
  let M_star : ℝ := c₂ + 2 * C_star + |γ|
  have hM_nn : 0 ≤ M_star := by positivity
  have hcont (x y : W) : |B x y| ≤ M_star * N x * N y := by
    have hE_eq (v : W) : sipgEnergySq (fun w ↦ gradSq w + regSq w) jumpSq v =
        sipgExtendedEnergySq gradSq jumpSq regSq v := by
      simp only [sipgExtendedEnergySq_def, sipgEnergySq_def]; ring
    simpa only [hE_eq] using sipgBilinear_continuous (V := W) (aHat := (aHat · ·))
      (flux := (flux · ·)) (jump := (jump · ·)) (gradSq := fun v ↦ gradSq v + regSq v)
      (jumpSq := jumpSq) (γ := γ) hc₂ hCs (fun v ↦ add_nonneg (hgrad_nn v) (hreg_nn v)) hjump_nn
      haHat_cont hflux_cont hjump_cont x y
  have hgal (w_h : V_h) : B (u - u_h.1) w_h.1 = 0 := by
    change sipgBilinear _ _ _ _ _ _ = 0; rw [sipgBilinear_sub_left, hu_cons w_h, hu_h w_h, sub_self]
  have hB_sub_r (x y z : W) : B x (y - z) = B x y - B x z :=
    sipgBilinear_sub_right aHat flux jump γ x y z
  have hl2 : ‖ι (u - u_h.1)‖ ≤ M_star * σ_h * N (u - u_h.1) := by
    rcases eq_or_lt_of_le (norm_nonneg (ι (u - u_h.1))) with hl0 | hlpos
    · rw [← hl0]; exact mul_nonneg (mul_nonneg hM_nn hσ) (Real.sqrt_nonneg _)
    · have hpair : ‖ι (u - u_h.1)‖ * ‖ι (u - u_h.1)‖ = B (u - u_h.1) (ψ - ψ_h.1) := by
        rw [hB_sub_r, show B (u - u_h.1) ψ = ⟪ι (u - u_h.1), ι (u - u_h.1)⟫_ℝ from
          hψ_adj (u - u_h.1), hgal ψ_h, sub_zero, real_inner_self_eq_norm_mul_norm]
      have hle : ‖ι (u - u_h.1)‖ * ‖ι (u - u_h.1)‖ ≤
          M_star * N (u - u_h.1) * σ_h * ‖ι (u - u_h.1)‖ := by
        calc _ = B (u - u_h.1) (ψ - ψ_h.1) := hpair
          _ ≤ M_star * N (u - u_h.1) * N (ψ - ψ_h.1) := (le_abs_self _).trans (hcont _ _)
          _ ≤ M_star * N (u - u_h.1) * (σ_h * ‖ι (u - u_h.1)‖) := by gcongr
          _ = _ := by ring
      linarith [le_of_mul_le_mul_right hle hlpos]
  have hcoer := sipgPoisson_discrete_coercive V_h aHat flux jump gradSq jumpSq hc₁
    (fun w_h _ ↦ hgrad_nn w_h) (fun w_h _ ↦ hjump_nn w_h) haHat_coer hjump_diag hflux_disc hγ
  let e_h : V_h := v_h - u_h
  have he_ext : N e_h.1 ≤ Real.sqrt (1 + κ) * Real.sqrt (sipgEnergySq gradSq jumpSq e_h.1) := by
    rw [← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt (hreg_vh e_h.1 e_h.2)
  have hB : |B (u - v_h.1) e_h.1| ≤
      (M_star * N (u - v_h.1) * Real.sqrt (1 + κ)) * Real.sqrt (sipgEnergySq gradSq jumpSq e_h.1) :=
    calc |B (u - v_h.1) e_h.1| ≤ M_star * N (u - v_h.1) * N e_h.1 := hcont _ _
      _ ≤ M_star * N (u - v_h.1) *
            (Real.sqrt (1 + κ) * Real.sqrt (sipgEnergySq gradSq jumpSq e_h.1)) := by gcongr
      _ = _ := by ring
  have hEw := sipg_galerkin_diff_energy_le V_h aHat flux jump gradSq jumpSq hc₁ (by positivity)
    hgrad_nn hjump_nn hcoer hgal hB
  have he_bd : N e_h.1 ≤ (1 + κ) * (2 * M_star / c₁) * N (u - v_h.1) := calc
    N e_h.1 ≤ Real.sqrt (1 + κ) * (2 * (M_star * N (u - v_h.1) * Real.sqrt (1 + κ)) / c₁) :=
        he_ext.trans (mul_le_mul_of_nonneg_left hEw (Real.sqrt_nonneg _))
    _ = (Real.sqrt (1 + κ) * Real.sqrt (1 + κ)) * (2 * M_star / c₁) * N (u - v_h.1) := by ring
    _ = (1 + κ) * (2 * M_star / c₁) * N (u - v_h.1) := by rw [Real.mul_self_sqrt (by linarith)]
  have hu_ext : N (u - u_h.1) ≤ (1 + (1 + κ) * (2 * M_star / c₁)) * N (u - v_h.1) := by
    have hsum : u - u_h.1 = (u - v_h.1) + e_h.1 := by
      change u - u_h.1 = (u - v_h.1) + (v_h.1 - u_h.1); abel
    calc N (u - u_h.1) ≤ N (u - v_h.1) + N e_h.1 := by rw [hsum]; exact hExt_tri _ _
      _ ≤ N (u - v_h.1) + (1 + κ) * (2 * M_star / c₁) * N (u - v_h.1) := by gcongr
      _ = _ := by ring
  refine ⟨hl2, ?_⟩
  calc ‖ι (u - u_h.1)‖ ≤ M_star * σ_h * N (u - u_h.1) := hl2
    _ ≤ M_star * σ_h * ((1 + (1 + κ) * (2 * M_star / c₁)) * N (u - v_h.1)) := by gcongr
    _ = M_star * (1 + (1 + κ) * (2 * M_star / c₁)) * σ_h * N (u - v_h.1) := by ring

end SIPGErrorAndDuality

section SIPGWitnesses

private def fin2RankOneBilin (i j : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ u i * v j) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

/-- Gradient-square seminorm `(v 0) ^ 2` on `EuclideanSpace ℝ (Fin 2)` for SIPG witnesses. -/
def sipgFin2GradSq (v : EuclideanSpace ℝ (Fin 2)) : ℝ := (v 0) ^ 2

/-- Definitional unfolding of `sipgFin2GradSq`. -/
lemma sipgFin2GradSq_def (v : EuclideanSpace ℝ (Fin 2)) : sipgFin2GradSq v = (v 0) ^ 2 := by rfl

/-- Jump-square penalty seminorm `(v 1) ^ 2` on `EuclideanSpace ℝ (Fin 2)` for SIPG witnesses. -/
def sipgFin2JumpSq (v : EuclideanSpace ℝ (Fin 2)) : ℝ := (v 1) ^ 2

/-- Definitional unfolding of `sipgFin2JumpSq`. -/
lemma sipgFin2JumpSq_def (v : EuclideanSpace ℝ (Fin 2)) : sipgFin2JumpSq v = (v 1) ^ 2 := by rfl

/-- Bilinear bulk form `(u, v) ↦ u 0 * v 0` on `EuclideanSpace ℝ (Fin 2)`. -/
def sipgFin2AHat : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
  fin2RankOneBilin 0 0

/-- Evaluation formula for `sipgFin2AHat`. -/
@[simp, grind =]
lemma sipgFin2AHat_apply (u v : EuclideanSpace ℝ (Fin 2)) : sipgFin2AHat u v = u 0 * v 0 := by rfl

/-- Bilinear numerical flux consistency form `(u, v) ↦ u 0 * v 1` on `EuclideanSpace ℝ (Fin 2)`.
-/
def sipgFin2Flux : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
  fin2RankOneBilin 0 1

/-- Evaluation formula for `sipgFin2Flux`. -/
@[simp, grind =]
lemma sipgFin2Flux_apply (u v : EuclideanSpace ℝ (Fin 2)) : sipgFin2Flux u v = u 0 * v 1 := by rfl

/-- Bilinear jump penalty form `(u, v) ↦ u 1 * v 1` on `EuclideanSpace ℝ (Fin 2)`. -/
def sipgFin2Jump : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
  fin2RankOneBilin 1 1

/-- Evaluation formula for `sipgFin2Jump`. -/
@[simp, grind =]
lemma sipgFin2Jump_apply (u v : EuclideanSpace ℝ (Fin 2)) : sipgFin2Jump u v = u 1 * v 1 := by rfl

private lemma sipgFin2_energySq_eq_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    sipgEnergySq sipgFin2GradSq sipgFin2JumpSq v = ‖v‖ ^ 2 := by
  rw [sipgEnergySq_def, sipgFin2GradSq_def, sipgFin2JumpSq_def,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- **Positive SIPG Penalty-Threshold, Energy-Error, and Aubin–Nitsche Witness on
`EuclideanSpace ℝ (Fin 2)`.** -/
theorem sipg_fin2_sufficient_penalty_witness :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
    let V_h : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ℝ ∙ (2 • e₀ + e₁)
    let u_h : V_h :=
      ⟨(2 / 5 : ℝ) • (2 • e₀ + e₁), Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩
    let ι : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap
    (∀ v : EuclideanSpace ℝ (Fin 2),
      (1 / 2 : ℝ) * sipgEnergySq sipgFin2GradSq sipgFin2JumpSq v ≤
        sipgBilinear (sipgFin2AHat · ·) (sipgFin2Flux · ·) (sipgFin2Jump · ·) (5 / 2) v v) ∧
      Real.sqrt (sipgEnergySq sipgFin2GradSq sipgFin2JumpSq (e₀ - u_h.1)) ≤
        (1 + 2 * (1 + 1 + 1 + |(5 / 2 : ℝ)|) / 1) *
          Real.sqrt (sipgEnergySq sipgFin2GradSq sipgFin2JumpSq (e₀ - (0 : V_h).1)) ∧
      0 < ‖ι (e₀ - u_h.1)‖ ∧
      ‖ι (e₀ - u_h.1)‖ ≤
        (1 + 2 * 1 + |(5 / 2 : ℝ)|) * 2 *
          Real.sqrt (sipgExtendedEnergySq sipgFin2GradSq sipgFin2JumpSq (fun _ ↦ 0)
            (e₀ - u_h.1)) := by
  intro e₀ e₁ V_h u_h ι
  have hgnn : ∀ v, 0 ≤ sipgFin2GradSq v := fun v ↦ sq_nonneg (v 0)
  have hjnn : ∀ v, 0 ≤ sipgFin2JumpSq v := fun v ↦ sq_nonneg (v 1)
  have ha_c (v : EuclideanSpace ℝ (Fin 2)) : 1 * sipgFin2GradSq v ≤ sipgFin2AHat v v := by
    simp [sipgFin2GradSq_def, sq]
  have hj_d (v : EuclideanSpace ℝ (Fin 2)) : sipgFin2Jump v v = sipgFin2JumpSq v := by
    simp [sipgFin2JumpSq_def, sq]
  have hf_b (u v : EuclideanSpace ℝ (Fin 2)) :
      |sipgFin2Flux u v| ≤ 1 * Real.sqrt (sipgFin2GradSq u) * Real.sqrt (sipgFin2JumpSq v) := by
    simp [sipgFin2GradSq_def, sipgFin2JumpSq_def, Real.sqrt_sq_eq_abs, abs_mul]
  have ha_ct (u v : EuclideanSpace ℝ (Fin 2)) :
      |sipgFin2AHat u v| ≤ 1 * Real.sqrt (sipgFin2GradSq u) * Real.sqrt (sipgFin2GradSq v) := by
    simp [sipgFin2GradSq_def, Real.sqrt_sq_eq_abs, abs_mul]
  have hj_ct (u v : EuclideanSpace ℝ (Fin 2)) :
      |sipgFin2Jump u v| ≤ Real.sqrt (sipgFin2JumpSq u) * Real.sqrt (sipgFin2JumpSq v) := by
    simp [sipgFin2JumpSq_def, Real.sqrt_sq_eq_abs, abs_mul]
  have hEt (x y : EuclideanSpace ℝ (Fin 2)) :
      Real.sqrt (sipgEnergySq sipgFin2GradSq sipgFin2JumpSq (x + y)) ≤
        Real.sqrt (sipgEnergySq sipgFin2GradSq sipgFin2JumpSq x) +
          Real.sqrt (sipgEnergySq sipgFin2GradSq sipgFin2JumpSq y) := by
    simp_rw [sipgFin2_energySq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]; exact norm_add_le x y
  have hgal (w_h : V_h) :
      sipgBilinear (sipgFin2AHat · ·) (sipgFin2Flux · ·) (sipgFin2Jump · ·) (5 / 2) u_h.1 w_h.1 =
      sipgBilinear (sipgFin2AHat · ·) (sipgFin2Flux · ·) (sipgFin2Jump · ·) (5 / 2) e₀ w_h.1 := by
    rcases Submodule.mem_span_singleton.mp w_h.2 with ⟨c, hc⟩; rw [← hc]
    simp [sipgBilinear_def, u_h, e₀, e₁]; ring
  have hErr := (sipgPoisson_coercivity_energyError V_h sipgFin2AHat sipgFin2Flux sipgFin2Jump
    sipgFin2GradSq sipgFin2JumpSq (fun v ↦ Real.sqrt (sipgEnergySq sipgFin2GradSq sipgFin2JumpSq v))
    (c₁ := 1) (c₂ := 1) (C_tr := 1) (C_star := 1) (γ := 5 / 2)
    zero_lt_one zero_le_one zero_le_one zero_le_one hgnn hjnn hEt (fun _ ↦ le_rfl)
    (fun w _ ↦ ha_c w) (fun w _ ↦ hj_d w) (fun u _ v _ ↦ hf_b u v) (fun z w _ ↦ ha_ct z w)
    (fun z w _ ↦ (hf_b z w).trans <| mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (hjnn z))) zero_le_one) (Real.sqrt_nonneg _))
    (fun w _ z ↦ hf_b w z) (fun z w _ ↦ hj_ct z w) (by norm_num) (fun _ ↦ rfl) hgal 0).2
  let ψ : EuclideanSpace ℝ (Fin 2) := (1 / 3 : ℝ) • e₀ + (2 / 15 : ℝ) • e₁
  have hι_v : ι (e₀ - u_h.1) = 1 / 5 := by simp [ι, u_h, e₀, e₁]; norm_num
  have hψ_a : Real.sqrt (sipgExtendedEnergySq sipgFin2GradSq sipgFin2JumpSq
      (fun _ ↦ 0) (ψ - (0 : V_h).1)) ≤ 2 * ‖ι (e₀ - u_h.1)‖ := by
    rw [Submodule.coe_zero, sub_zero, hι_v, Real.norm_of_nonneg (by norm_num),
      sipgExtendedEnergySq_def, add_zero, sipgFin2_energySq_eq_norm_sq,
        Real.sqrt_sq (norm_nonneg _)]
    have hsq : ‖ψ‖ ^ 2 ≤ (2 * (1 / 5 : ℝ)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [ψ, e₀, e₁]; norm_num
    nlinarith [norm_nonneg ψ]
  have hAN := (sipg_aubinNitsche_l2Error ι V_h sipgFin2AHat sipgFin2Flux sipgFin2Jump
    sipgFin2GradSq sipgFin2JumpSq (fun _ ↦ 0) (c₁ := 1) (c₂ := 1) (C_tr := 1) (C_star := 1)
    (γ := 5 / 2) (κ := 0) (σ_h := 2) zero_lt_one zero_le_one zero_le_one le_rfl (by norm_num)
    hgnn hjnn (fun _ ↦ le_rfl) (fun x y ↦ by simpa [sipgExtendedEnergySq_def] using hEt x y)
    (fun w _ ↦ ha_c w) (fun w _ ↦ hj_d w) (fun u _ v _ ↦ hf_b u v)
    (fun _ _ ↦ by simp [sipgExtendedEnergySq_def])
    (fun u v ↦ by simpa using ha_ct u v) (fun u v ↦ by simpa using hf_b u v) hj_ct
    (by norm_num) (fun _ ↦ rfl) hgal
    (fun w ↦ by rw [hι_v]; simp [sipgBilinear_def, ψ, e₀, e₁, ι]; ring) hψ_a 0).1
  exact ⟨sipgBilinear_coercive (V := EuclideanSpace ℝ (Fin 2)) (aHat := (sipgFin2AHat · ·))
    (flux := (sipgFin2Flux · ·)) (jump := (sipgFin2Jump · ·)) (gradSq := sipgFin2GradSq)
    (jumpSq := sipgFin2JumpSq) zero_lt_one hgnn hjnn ha_c hj_d hf_b (by norm_num),
    hErr, by rw [hι_v, Real.norm_of_nonneg (by norm_num)]; norm_num, hAN⟩

/-- **Negative SIPG Penalty-Threshold Sharpness Witness on `EuclideanSpace ℝ (Fin 2)`.** -/
theorem sipg_fin2_penalty_failure_witness :
    (∀ γ : ℝ, γ < 1 → ∃ v : EuclideanSpace ℝ (Fin 2),
      0 < sipgEnergySq sipgFin2GradSq sipgFin2JumpSq v ∧
        sipgBilinear (sipgFin2AHat · ·) (sipgFin2Flux · ·) (sipgFin2Jump · ·) γ v v < 0) ∧
    (∀ γ : ℝ, γ ≤ 1 → ∀ α : ℝ, 0 < α → ∃ v : EuclideanSpace ℝ (Fin 2),
      0 < sipgEnergySq sipgFin2GradSq sipgFin2JumpSq v ∧
        sipgBilinear (sipgFin2AHat · ·) (sipgFin2Flux · ·) (sipgFin2Jump · ·) γ v v <
          α * sipgEnergySq sipgFin2GradSq sipgFin2JumpSq v) := by
  refine ⟨fun γ hγ ↦ ?_, fun γ hγ α hα ↦ ?_⟩
  · obtain ⟨w, hwE, hwB⟩ := sipg_fin2_penalty_necessary hγ
    exact ⟨WithLp.toLp 2 w,
      by simpa [sipgEnergySq_def, sipgFin2GradSq_def, sipgFin2JumpSq_def] using hwE,
      by simpa [sipgBilinear_def, sipgFin2AHat_apply, sipgFin2Flux_apply, sipgFin2Jump_apply]
        using hwB⟩
  · let v : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single (0 : Fin 2) 1 + EuclideanSpace.single (1 : Fin 2) 1
    refine ⟨v, by simp [sipgEnergySq_def, sipgFin2GradSq_def, sipgFin2JumpSq_def, v], ?_⟩
    have hE : sipgEnergySq sipgFin2GradSq sipgFin2JumpSq v = 2 := by
      simp [sipgEnergySq_def, sipgFin2GradSq_def, sipgFin2JumpSq_def, v]; norm_num
    have hB : sipgBilinear (sipgFin2AHat · ·) (sipgFin2Flux · ·) (sipgFin2Jump · ·) γ v v =
        γ - 1 := by simp [sipgBilinear_def, v]; ring
    rw [hE, hB]; linarith

end SIPGWitnesses
end NumericalAnalysis.BrezziFETIBayesInv
end
