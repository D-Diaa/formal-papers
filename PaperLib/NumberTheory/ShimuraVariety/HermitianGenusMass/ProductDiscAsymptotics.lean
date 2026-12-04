/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.QuadraticEulerZeta
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.ModuleCovolume

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.RingTheory.Complex
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.RingTheory.DedekindDomain.PseudoBasis

/-!
# Archimedean Product-Disc Lattice-Coset and Divisor-Sum Asymptotics

Let $E / F$ be a CM quadratic extension ($[E : F] = 2$, $\sigma \ne 1$, $F$ totally real, $E$
totally complex) and $(V, H)$ a totally positive-definite Hermitian space of rank $n$ over
$(E / F, \sigma)$ (`PaperLib.UnitaryShimura.CMHermitianSpace`). Following H. Braun (*Ann. of Math.*
(2)
**42** (1941), 831–868), G. Shimura (CBMS **93**, AMS, 1997, §17), and W. T. Gan, J. P. Hanke,
and J.-K. Yu (*Publ. Math. Inst. Hautes Études Sci.* **93** (2001), 149–196), this module proves:

1. **Side-A Hermitian product-disc coset asymptotic** (`tendsto_card_productDisc_coset_div_pow`):
counts
   $z \in L'_0$ in $L'_0 \subseteq L' \subseteq (L')^\vee$ with $w(Q_H(x_0 + z)) \le m^2$ at all
   $w \mid \infty$, cancelling the basis Gram norm against $\sqrt{[(L')^\vee : L']}$.
2. **Side-B totally positive product-disc divisor-sum asymptotic** (`congruenceProductDisc`,
   `finite_congruenceProductDisc`, `tendsto_sum_productDisc_divisor_div_pow`): proves finiteness and
   the $m \to \infty$ limit of the weighted divisor sum over totally positive
   $t \equiv 1 \pmod{M_0}$ bounded by $m^2$ at all infinite places of $F$.

-/

public section

noncomputable section

open PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass
open Bornology Complex Filter Finset IsDedekindDomain MeasureTheory NumberField
  NumberField.InfinitePlace NumberField.mixedEmbedding UnitaryShimura PaperLib.UnitaryShimura
  AdicLatticeGluing
  GenusInvariance AdicHermitianGenus HermitianWittHasse LevelGenusMass QuasiSelfDual
  QuadraticEulerZeta
open scoped ComplexOrder ENNReal Matrix NumberField Pointwise Topology nonZeroDivisors
  AdicLatticeGluing GenusInvariance AdicHermitianGenus HermitianWittHasse LevelGenusMass
  QuasiSelfDual QuadraticEulerZeta

namespace PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.ProductDiscAsymptotics
/-! ### 1. Side-A Hermitian Product-Disc Lattice-Coset Asymptotic -/

section SideAProductDiscAsymptotic

private theorem eq_of_sq_eq_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b ^ 2 = a ^ 2) :
    a = b := by nlinarith [sq_nonneg (a - b)]

private theorem isBounded_smul_set {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) {A : Set E} (hA : IsBounded A) : IsBounded (c • A) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hA
  exact isBounded_iff_forall_norm_le.mpr ⟨|c| * max C 0, fun _ ⟨x, hx, hyx⟩ ↦ by
    subst hyx
    rw [_root_.norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hC x hx).trans (le_max_left _ _)) (abs_nonneg c)⟩

private theorem isBounded_preimage_cle {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂] (e : E₁ ≃L[ℝ] E₂) {A : Set E₂}
    (hA : IsBounded A) : IsBounded (e ⁻¹' A) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hA
  exact isBounded_iff_forall_norm_le.mpr ⟨‖(e.symm : E₂ →L[ℝ] E₁)‖ * max C 0, fun x hx ↦ by
    rw [← e.symm_apply_apply x]
    exact ((e.symm : E₂ →L[ℝ] E₁).le_opNorm (e x)).trans
      (mul_le_mul_of_nonneg_left ((hC (e x) hx).trans (le_max_left _ _)) (norm_nonneg _))⟩

private theorem card_productDisc_shifted_tendsto_pi {ι : Type*} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L]
    {s : Set (ι → ℝ)} (hs_bdd : IsBounded s) (hs_meas : MeasurableSet s)
    (hs_conv : Convex ℝ s) (hs_0 : (0 : ι → ℝ) ∈ interior s)
    (hs_front : volume (frontier s) = 0) (y₀ : ι → ℝ) :
    Tendsto (fun m : ℕ ↦
      ((Nat.card {z : L // (z : ι → ℝ) + y₀ ∈ (m : ℝ) • s} : ℕ) : ℝ) / (m : ℝ) ^ Fintype.card ι)
      atTop (𝓝 (volume.real s / ZLattice.covolume L)) := by
  have hdim : Module.finrank ℝ (ι → ℝ) = Fintype.card ι := Module.finrank_fintype_fun_eq_card ℝ
  have hscale : ∀ {r : ℝ}, 0 < r → Tendsto (fun m : ℕ ↦
      ((Nat.card {z : L // (z : ι → ℝ) ∈ (m : ℝ) • (r • s)} : ℕ) : ℝ) / (m : ℝ) ^ Fintype.card ι)
      atTop (𝓝 (r ^ Fintype.card ι * (volume.real s / ZLattice.covolume L))) := fun {r} hr ↦ by
    let u : Units ℝ := Units.mk0 r hr.ne'
    have hrs_bdd : IsBounded (r • s) := isBounded_smul_set r hs_bdd
    have hrs_meas : MeasurableSet (r • s) :=
      (Homeomorph.smul u).toMeasurableEquiv.measurableSet_image.mpr hs_meas
    have hrs_front : volume (frontier (r • s)) = 0 := by
      have himg : ∀ A : Set (ι → ℝ), (Homeomorph.smul u) '' A = r • A := fun A ↦ Set.ext fun x ↦
        ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (Units.smul_def u y).symm.trans hyx⟩,
          fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, (Units.smul_def u y).trans hyx⟩⟩
      have hfr := ((Homeomorph.smul u).image_frontier s).symm
      rw [himg s, himg (frontier s)] at hfr
      rw [hfr, Measure.addHaar_smul volume r (frontier s), hs_front, mul_zero]
    have ht := ZLattice.covolume.tendsto_card_div_pow L (IsZLattice.basis L)
      hrs_bdd hrs_meas hrs_front
    rw [measureReal_def, Measure.addHaar_smul volume r s, hdim, abs_of_pos (pow_pos hr _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _), ← measureReal_def,
      mul_div_assoc] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    congr 2
    exact Nat.card_congr
      { toFun := fun y ↦ ⟨⟨(m : ℝ) • y.1, by
            rcases y.2.2 with ⟨w, hw, hwy⟩
            rw [← hwy, smul_inv_smul₀ hm_ne]
            exact hw⟩,
          ⟨y.1, y.2.1, rfl⟩⟩
        invFun := fun z ↦ ⟨(m : ℝ)⁻¹ • (z : ι → ℝ),
          ⟨by rcases z.2 with ⟨w, hw, hzw⟩
              rw [← hzw, inv_smul_smul₀ hm_ne]
              exact hw,
            ⟨z.1, z.1.2, rfl⟩⟩⟩
        left_inv := fun y ↦ Subtype.ext (inv_smul_smul₀ hm_ne y.1)
        right_inv := fun z ↦ Subtype.ext (Subtype.ext (smul_inv_smul₀ hm_ne z.1.1)) }
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hs_0)
  rw [Metric.tendsto_atTop]
  intro η hη
  set V := volume.real s / ZLattice.covolume L
  have hcont : Continuous (fun t : ℝ ↦ t ^ Fintype.card ι * V) := by fun_prop
  obtain ⟨θ, hθ_pos, hθ⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := 1)) (η / 2) (half_pos hη)
  let ε : ℝ := min (1 / 2) (θ / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hθ_pos)
  have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1sub_pos : 0 < 1 - ε := sub_pos.mpr hε_lt1
  have h1add_pos : 0 < 1 + ε := by linarith
  have hε_ltθ : ε < θ := (min_le_right _ _).trans_lt (half_lt_self hθ_pos)
  have hlo_close : |(1 - ε) ^ Fintype.card ι * V - V| < η / 2 := by
    simpa [Real.dist_eq] using hθ
      (by rwa [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε_pos])
  have hhi_close : |(1 + ε) ^ Fintype.card ι * V - V| < η / 2 := by
    simpa [Real.dist_eq] using hθ (by rwa [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε_pos])
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp (hscale h1sub_pos)) (η / 2) (half_pos hη)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp (hscale h1add_pos)) (η / 2) (half_pos hη)
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (2 * ‖y₀‖ / (ε * δ))
  refine ⟨max (max (max N₁ N₂) N₃) 1, fun m hm ↦ ?_⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by have := (le_max_right _ _).trans hm
                                                    omega)
  have hmN₁ : N₁ ≤ m :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hm
  have hmN₂ : N₂ ≤ m :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans hm
  have hmN₃ : N₃ ≤ m := ((le_max_right _ _).trans (le_max_left _ _)).trans hm
  have hy_norm : ‖(ε * (m : ℝ))⁻¹ • y₀‖ < δ := by
    rw [_root_.norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos hε_pos hm_pos).le),
      inv_mul_eq_div, div_lt_iff₀ (mul_pos hε_pos hm_pos)]
    have hgt : 2 * ‖y₀‖ / (ε * δ) < (m : ℝ) := hN₃.trans_le (by exact_mod_cast hmN₃)
    rw [div_lt_iff₀ (mul_pos hε_pos hδ_pos)] at hgt
    nlinarith [norm_nonneg y₀, mul_pos hε_pos hδ_pos]
  have hpos_mem : (ε * (m : ℝ))⁻¹ • y₀ ∈ s :=
    hball (Metric.mem_ball.mpr (by rwa [dist_zero_right]))
  have hneg_mem : -((ε * (m : ℝ))⁻¹ • y₀) ∈ s :=
    hball (Metric.mem_ball.mpr (by rwa [dist_zero_right, norm_neg]))
  have hsub_lo : ∀ z : L,
      (z : ι → ℝ) ∈ (m : ℝ) • ((1 - ε) • s) → (z : ι → ℝ) + y₀ ∈ (m : ℝ) • s := by
    rintro z ⟨u, ⟨x, hx, rfl⟩, hzu⟩
    refine ⟨(1 - ε) • x + ε • ((ε * (m : ℝ))⁻¹ • y₀),
      hs_conv hx hpos_mem h1sub_pos.le hε_pos.le (sub_add_cancel 1 ε), ?_⟩
    dsimp only at hzu ⊢
    rw [smul_add, hzu, smul_smul, smul_smul,
      show (m : ℝ) * ε * (ε * (m : ℝ))⁻¹ = 1 by
        have := hm_pos.ne'
        have := hε_pos.ne'
        field_simp, one_smul]
  have hsub_hi : ∀ z : L,
      (z : ι → ℝ) + y₀ ∈ (m : ℝ) • s → (z : ι → ℝ) ∈ (m : ℝ) • ((1 + ε) • s) := by
    rintro z ⟨x, hx, hzx⟩
    dsimp only at hzx
    have ha : 0 ≤ (1 + ε)⁻¹ := inv_nonneg.mpr h1add_pos.le
    have hab : (1 + ε)⁻¹ + ε * (1 + ε)⁻¹ = 1 := by
      have := h1add_pos.ne'
      field_simp
    let w := (1 + ε)⁻¹ • x + (ε * (1 + ε)⁻¹) • (-((ε * (m : ℝ))⁻¹ • y₀))
    refine ⟨(1 + ε) • w, ⟨w, hs_conv hx hneg_mem ha (mul_nonneg hε_pos.le ha) hab, rfl⟩, ?_⟩
    dsimp only
    have h1 : (1 + ε) • w = x - (m : ℝ)⁻¹ • y₀ := by
      simp only [w, smul_add, smul_neg, smul_smul]
      rw [mul_inv_cancel₀ h1add_pos.ne', one_smul,
        show (1 + ε) * (ε * (1 + ε)⁻¹ * (ε * (m : ℝ))⁻¹) = (m : ℝ)⁻¹ by
          have := h1add_pos.ne'
          have := hε_pos.ne'
          have := hm_pos.ne'
          field_simp]
      abel
    rw [h1, smul_sub, smul_inv_smul₀ hm_pos.ne', hzx, add_sub_cancel_right]
  let T_lo := {z : L // (z : ι → ℝ) ∈ (m : ℝ) • ((1 - ε) • s)}
  let T_mid := {z : L // (z : ι → ℝ) + y₀ ∈ (m : ℝ) • s}
  let T_hi := {z : L // (z : ι → ℝ) ∈ (m : ℝ) • ((1 + ε) • s)}
  let S_hi : Set (ι → ℝ) := (L : Set (ι → ℝ)) ∩ ((m : ℝ) • ((1 + ε) • s))
  have hfin_hi : Finite T_hi := by
    let bL := IsZLattice.basis L
    have h_inter : S_hi.Finite := by
      dsimp only [S_hi]
      rw [Set.inter_comm, ← bL.ofZLatticeBasis_span ℝ L]
      exact ZSpan.setFinite_inter (bL.ofZLatticeBasis ℝ L)
        (isBounded_smul_set (m : ℝ) (isBounded_smul_set (1 + ε) hs_bdd))
    have : Finite ↑S_hi := h_inter.to_subtype
    exact Finite.of_injective (fun z : T_hi ↦ (⟨z.1.1, z.1.2, z.2⟩ : ↑S_hi))
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun u : ↑S_hi ↦ u.1) h))
  have hfin_mid : Finite T_mid :=
    Finite.of_injective (fun z : T_mid ↦ (⟨z.1, hsub_hi z.1 z.2⟩ : T_hi))
      fun _ _ h ↦ Subtype.ext (congrArg (fun u : T_hi ↦ u.1) h)
  have hdiv1 : ((Nat.card T_lo : ℕ) : ℝ) / (m : ℝ) ^ Fintype.card ι ≤
      ((Nat.card T_mid : ℕ) : ℝ) / (m : ℝ) ^ Fintype.card ι :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr <| Nat.card_le_card_of_injective
      (fun z : T_lo ↦ (⟨z.1, hsub_lo z.1 z.2⟩ : T_mid))
      fun _ _ h ↦ Subtype.ext (congrArg (fun u : T_mid ↦ u.1) h)) (pow_nonneg hm_pos.le _)
  have hdiv2 : ((Nat.card T_mid : ℕ) : ℝ) / (m : ℝ) ^ Fintype.card ι ≤
      ((Nat.card T_hi : ℕ) : ℝ) / (m : ℝ) ^ Fintype.card ι :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr <| Nat.card_le_card_of_injective
      (fun z : T_mid ↦ (⟨z.1, hsub_hi z.1 z.2⟩ : T_hi))
      fun _ _ h ↦ Subtype.ext (congrArg (fun u : T_hi ↦ u.1) h)) (pow_nonneg hm_pos.le _)
  have hb_lo := hN₁ m hmN₁
  have hb_hi := hN₂ m hmN₂
  rw [Real.dist_eq] at hb_lo hb_hi ⊢
  rw [abs_lt] at hb_lo hb_hi hlo_close hhi_close ⊢
  exact ⟨by linarith, by linarith⟩

/-- Continuous `ℝ`-linear equivalence uncurrying `((α × β) → γ) ≃L[ℝ] (α → β → γ)`. -/
@[expose]
def uncurryLinearEquiv (α β γ : Type*) [Fintype α] [Fintype β]
    [NormedAddCommGroup γ] [NormedSpace ℝ γ] [FiniteDimensional ℝ γ] :
    ((α × β) → γ) ≃L[ℝ] (α → β → γ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun f i j ↦ f (i, j), invFun := fun g p ↦ g p.1 p.2
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Pointwise evaluation of `uncurryLinearEquiv`. -/
@[scoped simp]
theorem uncurryLinearEquiv_apply (α β γ : Type*) [Fintype α] [Fintype β]
    [NormedAddCommGroup γ] [NormedSpace ℝ γ] [FiniteDimensional ℝ γ]
    (f : (α × β) → γ) (i : α) (j : β) :
    uncurryLinearEquiv α β γ f i j = f (i, j) :=
  rfl

private theorem measurePreserving_uncurry_pi (α β γ : Type*) [Fintype α] [Fintype β]
    [NormedAddCommGroup γ] [NormedSpace ℝ γ] [FiniteDimensional ℝ γ]
    [MeasureSpace γ] [SigmaFinite (volume : Measure γ)] :
    MeasurePreserving (uncurryLinearEquiv α β γ) volume volume := by
  let e : ((α × β) → γ) ≃ᵐ (α → β → γ) := MeasurableEquiv.mk
    (Equiv.mk (fun f i j ↦ f (i, j)) (fun g p ↦ g p.1 p.2) (fun _ ↦ rfl) (fun _ ↦ rfl))
    (Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ measurable_pi_apply (i, j))
    (Measurable.of_eval fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1))
  suffices hsymm : MeasurePreserving e.symm volume volume by convert hsymm.symm using 1
                                                             rfl
  refine ⟨e.symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs),
    show e.symm ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun i : α ↦ Set.univ.pi (fun j : β ↦ s (i, j)))
      by ext g
         simp [e, Prod.forall], MeasureTheory.volume_pi, Measure.pi_pi]
  simp_rw [MeasureTheory.volume_pi, Measure.pi_pi]
  exact (Fintype.prod_prod_type fun p ↦ volume (s p)).symm

private theorem covolume_smul_nat_pi {ι : Type*} [Fintype ι]
    (L : Submodule ℤ (ι → ℝ)) [DiscreteTopology L] [IsZLattice ℝ L] {M : ℕ} (hM : 0 < M)
    (LM : Submodule ℤ (ι → ℝ)) [DiscreteTopology LM] [IsZLattice ℝ LM]
    (hLM : ∀ y : ι → ℝ, y ∈ LM ↔ ∃ x ∈ L, (M : ℝ) • x = y) :
    ZLattice.covolume LM = (M : ℝ) ^ Fintype.card ι * ZLattice.covolume L := by
  classical
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  let b : Module.Basis ι ℤ L := IsZLattice.basis L
  let fM_lin : L →ₗ[ℤ] LM :=
    { toFun := fun x ↦ ⟨(M : ℝ) • (x : ι → ℝ), (hLM _).mpr ⟨x.1, x.2, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (smul_add (M : ℝ) x.1 y.1)
      map_smul' := fun c x ↦ Subtype.ext (smul_comm c (M : ℝ) x.1).symm }
  let fM : L ≃ₗ[ℤ] LM := LinearEquiv.ofBijective fM_lin
    ⟨fun _ _ h ↦ Subtype.ext (smul_right_injective _ hM_pos.ne' (congrArg Subtype.val h)),
      fun y ↦
          let ⟨x, hx, hxy⟩ := (hLM y.1).mp y.2
          ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  rw [ZLattice.covolume_eq_det LM (b.map fM), ZLattice.covolume_eq_det L b,
    show Matrix.of (((↑) : LM → (ι → ℝ)) ∘ b.map fM) = (M : ℝ) • Matrix.of (((↑) : L → _) ∘ b)
      by ext
         rfl, Matrix.det_smul, abs_mul, abs_of_pos (pow_pos hM_pos _)]

private theorem exists_sq_eq_of_posDef {n : ℕ} (hn1 : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef) :
    0 < (M.det).re ∧ ∃ B : Matrix (Fin n) (Fin n) ℂ, Bᴴ * B = M ∧
      |LinearMap.det ((Matrix.toLin' B).restrictScalars ℝ)| = (M.det).re := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn1
  let U : Matrix (Fin n) (Fin n) ℂ := hM.1.eigenvectorUnitary
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal fun i ↦ (Real.sqrt (hM.1.eigenvalues i) : ℂ)
  let B : Matrix (Fin n) (Fin n) ℂ := D * star U
  have hD_conj : Dᴴ = D := by
    ext i j
    simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · simp [hij]
    · simp [hij, Ne.symm]
  have hB_sq : Bᴴ * B = M := by
    have hU_star : (star U)ᴴ = U := star_star U
    calc Bᴴ * B = (U * Dᴴ) * (D * star U) := by simp [B, Matrix.conjTranspose_mul, hU_star]
      _ = U * (D * D) * star U := by
          rw [hD_conj]
          simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (RCLike.ofReal ∘ hM.1.eigenvalues) * star U := by
          congr 2
          ext i j
          simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Function.comp_apply]
          split_ifs
          · exact (Complex.ofReal_mul _ _).symm.trans
              (congrArg Complex.ofReal (Real.mul_self_sqrt (hM.eigenvalues_pos i).le))
          · rfl
      _ = M := hM.1.spectral_theorem.symm
  have hdetM_pos : 0 < (M.det).re := by
    rw [hM.1.det_eq_prod_eigenvalues]
    change 0 < (∏ i : Fin n, ((hM.1.eigenvalues i : ℝ) : ℂ)).re
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
    exact Finset.prod_pos fun i _ ↦ hM.eigenvalues_pos i
  refine ⟨hdetM_pos, B, hB_sq, ?_⟩
  rw [LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply]
  have hdet_eq : (Bᴴ * B).det = M.det := congrArg Matrix.det hB_sq
  rw [Matrix.det_mul, Matrix.det_conjTranspose, RCLike.star_def, mul_comm,
    Complex.mul_conj] at hdet_eq
  have hre := congrArg Complex.re hdet_eq
  rw [Complex.ofReal_re] at hre
  rw [hre, abs_of_pos hdetM_pos]

private theorem ellipsoid_volume_bounded_convex {n : ℕ} (hn1 : 1 ≤ n)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosDef) :
    volume {z : Fin n → ℂ | (star z ⬝ᵥ (M *ᵥ z)).re ≤ 1} =
      ENNReal.ofReal ((Real.pi ^ n / (Nat.factorial n : ℝ)) * ((M.det).re)⁻¹) ∧
    volume {z : Fin n → ℂ | (star z ⬝ᵥ (M *ᵥ z)).re < 1} =
      ENNReal.ofReal ((Real.pi ^ n / (Nat.factorial n : ℝ)) * ((M.det).re)⁻¹) ∧
    IsBounded {z : Fin n → ℂ | (star z ⬝ᵥ (M *ᵥ z)).re ≤ 1} ∧
    Convex ℝ {z : Fin n → ℂ | (star z ⬝ᵥ (M *ᵥ z)).re ≤ 1} := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn1
  obtain ⟨hdetM_pos, B, hB_sq, hdet_lin⟩ := exists_sq_eq_of_posDef hn1 hM
  have hquad : ∀ z : Fin n → ℂ,
      (star z ⬝ᵥ (M *ᵥ z)).re = ∑ i : Fin n, ‖(B *ᵥ z) i‖ ^ (2 : ℝ) := fun z ↦ by
    rw [← hB_sq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_sum, Complex.ofReal_re, Real.rpow_two]
  have hdet_ne : LinearMap.det ((Matrix.toLin' B).restrictScalars ℝ) ≠ 0 := by
    rw [← abs_ne_zero, hdet_lin]
    exact hdetM_pos.ne'
  have hgam : (Real.pi * Real.Gamma (2 / 2 + 1)) ^ n / Real.Gamma (2 * (n : ℝ) / 2 + 1) =
      Real.pi ^ n / (Nat.factorial n : ℝ) := by
    rw [show (2 : ℝ) / 2 + 1 = 2 by norm_num, show (2 : ℝ) * (n : ℝ) / 2 + 1 = (n : ℝ) + 1 by ring,
      Real.Gamma_two, mul_one, Real.Gamma_nat_eq_factorial]
  have hball_le : volume {u : Fin n → ℂ | ∑ i : Fin n, ‖u i‖ ^ (2 : ℝ) ≤ 1} =
      ENNReal.ofReal (Real.pi ^ n / (Nat.factorial n : ℝ)) := by
    have hv := Complex.volume_sum_rpow_le (Fin n) (p := 2) (by norm_num) 1
    have hset : {u : Fin n → ℂ | (∑ i : Fin n, ‖u i‖ ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ 1} =
        {u : Fin n → ℂ | ∑ i : Fin n, ‖u i‖ ^ (2 : ℝ) ≤ 1} := by
      ext u
      simp only [Set.mem_ofPred_eq]
      have hnn : 0 ≤ ∑ i : Fin n, ‖u i‖ ^ (2 : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
      exact ⟨fun h ↦ by
        have := Real.rpow_le_rpow (Real.rpow_nonneg hnn _) h (by norm_num : (0 : ℝ) ≤ 2)
        rwa [← Real.rpow_mul hnn, one_div_mul_cancel (by norm_num), Real.rpow_one,
          Real.one_rpow] at this, fun h ↦ Real.rpow_le_one hnn h (by norm_num)⟩
    rw [hset, ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin] at hv
    rw [hv, hgam]
  have hball_lt : volume {u : Fin n → ℂ | ∑ i : Fin n, ‖u i‖ ^ (2 : ℝ) < 1} =
      ENNReal.ofReal (Real.pi ^ n / (Nat.factorial n : ℝ)) := by
    have hv := Complex.volume_sum_rpow_lt_one (Fin n) (p := 2) (by norm_num)
    rw [Fintype.card_fin] at hv
    rw [hv, hgam]
  let fB : (Fin n → ℂ) →ₗ[ℝ] (Fin n → ℂ) := (Matrix.toLin' B).restrictScalars ℝ
  have hpre_le : {z : Fin n → ℂ | (star z ⬝ᵥ (M *ᵥ z)).re ≤ 1} =
      fB ⁻¹' {u : Fin n → ℂ | ∑ i : Fin n, ‖u i‖ ^ (2 : ℝ) ≤ 1} := by
        ext z
        simp [fB, hquad]
  have hpre_lt : {z : Fin n → ℂ | (star z ⬝ᵥ (M *ᵥ z)).re < 1} =
      fB ⁻¹' {u : Fin n → ℂ | ∑ i : Fin n, ‖u i‖ ^ (2 : ℝ) < 1} := by
        ext z
        simp [fB, hquad]
  have hB_unit : IsUnit (LinearMap.det fB) := isUnit_iff_ne_zero.mpr hdet_ne
  let eB : (Fin n → ℂ) ≃L[ℝ] (Fin n → ℂ) :=
    (LinearMap.equivOfIsUnitDet hB_unit).toContinuousLinearEquiv
  have heB_apply : ∀ z : Fin n → ℂ, eB z = B *ᵥ z := fun z ↦ by
    change (LinearMap.equivOfIsUnitDet hB_unit) z = B *ᵥ z
    rw [LinearMap.equivOfIsUnitDet_apply]
    rfl
  let ball2 : Set (Fin n → ℂ) := {u : Fin n → ℂ | ∑ i : Fin n, ‖u i‖ ^ 2 ≤ 1}
  have hball_bdd : IsBounded ball2 := isBounded_iff_forall_norm_le.mpr
    ⟨1, fun u hu ↦ (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      have hi := (Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (Finset.mem_univ i)).trans hu
      nlinarith [norm_nonneg (u i)]⟩
  have hball_conv : Convex ℝ ball2 := fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ by
    change ∑ i : Fin n, ‖a • u₁ i + b • u₂ i‖ ^ 2 ≤ 1
    have hstep : ∀ i : Fin n,
        ‖a • u₁ i + b • u₂ i‖ ^ 2 ≤ a * ‖u₁ i‖ ^ 2 + b * ‖u₂ i‖ ^ 2 := fun i ↦ by
      have htri : ‖a • u₁ i + b • u₂ i‖ ≤ a * ‖u₁ i‖ + b * ‖u₂ i‖ := (norm_add_le _ _).trans_eq
        (by rw [_root_.norm_smul, _root_.norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
      have hid : (a + b) * (a * ‖u₁ i‖ ^ 2 + b * ‖u₂ i‖ ^ 2) -
          (a * ‖u₁ i‖ + b * ‖u₂ i‖) ^ 2 = a * b * (‖u₁ i‖ - ‖u₂ i‖) ^ 2 := by ring
      have hnn : 0 ≤ a * b * (‖u₁ i‖ - ‖u₂ i‖) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans (by rw [hab, one_mul] at hid
                                                                linarith)
    calc ∑ i : Fin n, ‖a • u₁ i + b • u₂ i‖ ^ 2
        ≤ ∑ i : Fin n, (a * ‖u₁ i‖ ^ 2 + b * ‖u₂ i‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ hstep i
      _ = a * (∑ i : Fin n, ‖u₁ i‖ ^ 2) + b * (∑ i : Fin n, ‖u₂ i‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 1 := (add_le_add (mul_le_mul_of_nonneg_left hu₁ ha)
          (mul_le_mul_of_nonneg_left hu₂ hb)).trans_eq (by linear_combination hab)
  have himg : {z : Fin n → ℂ | (star z ⬝ᵥ (M *ᵥ z)).re ≤ 1} = eB ⁻¹' ball2 := by
    ext z
    simp [ball2, heB_apply, hquad]
  refine ⟨by rw [hpre_le, Measure.addHaar_preimage_linearMap volume hdet_ne, abs_inv, hdet_lin,
      hball_le, ← ENNReal.ofReal_mul (inv_nonneg.mpr hdetM_pos.le), mul_comm],
    by rw [hpre_lt, Measure.addHaar_preimage_linearMap volume hdet_ne, abs_inv, hdet_lin, hball_lt,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hdetM_pos.le), mul_comm],
    by rw [himg]
       exact isBounded_preimage_cle eB hball_bdd,
    by rw [himg]
       exact hball_conv.linear_preimage eB.toLinearMap⟩

private theorem exists_orthogonal_basis_of_isPosDefAt {F E : Type*}
    [Field F] [Field E] [Algebra F E] {σ : E ≃ₐ[F] E} {φ : E →+* ℂ} :
    ∀ (n : ℕ) {W : Type*} [AddCommGroup W] [Module E W] [FiniteDimensional E W]
      (H : CMHermitianSpace F E σ W),
      H.IsPosDefAt φ → Module.finrank E W = n →
      ∃ e : Module.Basis (Fin n) E W, ∀ i j : Fin n, i ≠ j → H.form (e i) (e j) = 0
  | 0, W, _, _, _, _, _, hdim => by
      have : Subsingleton W := Module.finrank_zero_iff.mp hdim
      exact ⟨Module.Basis.empty W, fun i ↦ False.elim (Nat.not_lt_zero i.1 i.2)⟩
  | m + 1, W, _, _, _, H, hpos, hdim => by
      have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := E) (hdim ▸ Nat.succ_pos m)
      obtain ⟨v₀, hv₀_ne⟩ := exists_ne (0 : W)
      have hv₀_form : H.form v₀ v₀ ≠ 0 := fun h0 ↦ by
        have hp := hpos v₀ hv₀_ne
        rw [h0, map_zero, Complex.zero_re] at hp
        exact lt_irrefl 0 hp
      let W' := orthComplement H v₀
      let H' := orthComplementSpace H v₀ hv₀_form
      have hpos' : H'.IsPosDefAt φ := fun w hw ↦ by
        rw [orthComplementSpace_form_apply]
        exact hpos w.1 (fun h0 ↦ hw (Subtype.ext h0))
      have hdim' : Module.finrank E W' = m := by
        have h := finrank_orthComplement_add_one H hv₀_form
        dsimp only [W'] at *
        omega
      obtain ⟨e', he'⟩ := exists_orthogonal_basis_of_isPosDefAt m H' hpos' hdim'
      let f : Fin (m + 1) → W := Fin.cons v₀ (fun j ↦ (e' j).1)
      have hf_orth : ∀ i j : Fin (m + 1), i ≠ j → H.form (f i) (f j) = 0 :=
        Fin.cases (Fin.cases (fun h ↦ (h rfl).elim) fun j _ ↦ by
            change H.form v₀ (e' j).1 = 0
            rw [H.symm (e' j).1 v₀, mem_orthComplement_iff.mp (e' j).2, map_zero])
          (fun i ↦ Fin.cases (fun _ ↦ mem_orthComplement_iff.mp (e' i).2) fun j hij ↦ by
            simpa [f, H', orthComplementSpace_form_apply] using
              he' i j (fun h ↦ hij (congrArg Fin.succ h)))
      have hf_li : LinearIndependent E f := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
        have hpair := congrArg (fun u ↦ H.form u (f i)) hc
        rw [H.form_zero_left, map_sum H.form, LinearMap.sum_apply,
          Finset.sum_eq_single i (fun k _ hki ↦ by rw [H.form_smul_left, hf_orth k i hki, mul_zero])
            (fun hi ↦ (hi (Finset.mem_univ i)).elim), H.form_smul_left] at hpair
        have hfi_ne : f i ≠ 0 := Fin.cases hv₀_ne (fun j h0 ↦ e'.ne_zero j (Subtype.ext h0)) i
        have hfi_form : H.form (f i) (f i) ≠ 0 := fun h0 ↦ by
          have hp := hpos (f i) hfi_ne
          rw [h0, map_zero, Complex.zero_re] at hp
          exact lt_irrefl 0 hp
        exact (mul_eq_zero.mp hpair).resolve_right hfi_form
      have hspan : ⊤ ≤ Submodule.span E (Set.range f) := fun v _ ↦ by
        let w : W' := ⟨v - (H.form v v₀ / H.form v₀ v₀) • v₀, mem_orthComplement_iff.mpr
          (by rw [map_sub H.form, LinearMap.sub_apply, H.form_smul_left,
            div_mul_cancel₀ _ hv₀_form, sub_self])⟩
        have hw : (w : W) = ∑ j : Fin m, e'.repr w j • (e' j).1 := by
          conv_lhs => rw [← e'.sum_repr w]
          rw [Submodule.coe_sum]
          rfl
        rw [show v = (H.form v v₀ / H.form v₀ v₀) • f 0 + ∑ j : Fin m, e'.repr w j • f j.succ by
          simp only [f, Fin.cons_zero, Fin.cons_succ, ← hw, w]
          abel]
        exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
          (Submodule.sum_mem _ fun j _ ↦
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, rfl⟩))
      exact ⟨Module.Basis.mk hf_li hspan, fun i j hij ↦ by simpa using hf_orth i j hij⟩

private theorem posDef_transpose_map_cmGramMatrix {F E V : Type*}
    [Field F] [NumberField F] [IsTotallyReal F] [Field E] [NumberField E] [IsTotallyComplex E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (H : CMHermitianSpace F E σ V) (hpos : H.IsTotallyPosDef)
    {n : ℕ} (hn : Module.finrank E V = n) (b₀ : Module.Basis (Fin n) E V) (φ : E →+* ℂ) :
    (((cmGramMatrix H b₀).map φ)ᵀ).PosDef := by
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  have hpos_φ := (CMHermitianSpace.isTotallyPosDef_iff_forall_complexEmbedding H).mp hpos φ
  obtain ⟨e, he_orth⟩ := exists_orthogonal_basis_of_isPosDefAt n H hpos_φ hn
  have hconj := cm_complexEmbedding_conj hσ φ
  let M : Matrix (Fin n) (Fin n) ℂ := ((cmGramMatrix H b₀).map φ)ᵀ
  let D : Matrix (Fin n) (Fin n) ℂ := ((cmGramMatrix H e).map φ)ᵀ
  let Q : Matrix (Fin n) (Fin n) ℂ := (e.toMatrix b₀).map φ
  have hD_diag : D = Matrix.diagonal (fun i ↦ φ (H.form (e i) (e i))) := by
    ext i j
    simp only [D, Matrix.transpose_apply, Matrix.map_apply, cmGramMatrix_apply,
      Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl]
    · rw [ite_eq_right hij, he_orth j i (Ne.symm hij), map_zero]
  have hD_pos : D.PosDef := hD_diag ▸ Matrix.PosDef.diagonal fun i ↦ Complex.lt_def.mpr
    ⟨by simpa using hpos_φ (e i) (e.ne_zero i), (H.im_complexEmbedding_form_self hσ φ (e i)).symm⟩
  have hrel : M = Qᴴ * D * Q := by
    ext j i
    simp only [M, D, Q, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.transpose_apply, Matrix.map_apply, cmGramMatrix_apply, Module.Basis.toMatrix_apply]
    conv_lhs => rw [← e.sum_repr (b₀ i), ← e.sum_repr (b₀ j)]
    rw [map_sum H.form, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [H.form_smul_left, map_sum, map_mul, map_sum, mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ by rw [H.form_smul_right, map_mul, hconj]
  have hQ_det : Q.det ≠ 0 := by
    dsimp only [Q]
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← Module.Basis.det_apply]
    exact (map_ne_zero φ).mpr (e.isUnit_det b₀).ne_zero
  change M.PosDef
  rw [hrel]
  exact hD_pos.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det Q).mpr (isUnit_iff_ne_zero.mpr hQ_det)))

private theorem absNorm_map_ringEquiv {K : Type*} [Field K] [NumberField K]
    (e : 𝓞 K ≃+* 𝓞 K) (I : Ideal (𝓞 K)) :
    Ideal.absNorm (Ideal.map e.toRingHom I) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  have hmap : I = Ideal.map (e.symm : 𝓞 K →+* 𝓞 K) (Ideal.map e.toRingHom I) := by
    rw [Ideal.map_map, show (e.symm : 𝓞 K →+* 𝓞 K).comp e.toRingHom = RingHom.id _ from
      RingHom.ext e.symm_apply_apply, Ideal.map_id]
  exact Nat.card_congr (Ideal.quotientEquiv (Ideal.map e.toRingHom I) I e.symm hmap).toEquiv

private theorem fg_and_span_map_of_isFullOELattice {E V : Type*}
    [Field E] [AddCommGroup V] [Module E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V] {n : ℕ} (b₀ : Module.Basis (Fin n) E V)
    {L : Submodule (𝓞 E) V} (hfull : IsFullOELattice L) :
    (L.map (b₀.equivFun.restrictScalars (𝓞 E)).toLinearMap).FG ∧
      Submodule.span E (L.map (b₀.equivFun.restrictScalars (𝓞 E)).toLinearMap : Set (Fin n → E)) =
        ⊤ := by
  refine ⟨(Module.Finite.iff_fg.mp hfull.2).map _, ?_⟩
  change Submodule.span E (b₀.equivFun.toLinearMap '' (L : Set V)) = ⊤
  rw [← Submodule.map_span, hfull.1, Submodule.map_top]
  ext x
  simp

private theorem exists_dual_pseudoBasis_and_norm_eq {F E V : Type*}
    [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) {n : ℕ} (b₀ : Module.Basis (Fin n) E V)
    (L' : Submodule (𝓞 E) V) (hfull : IsFullOELattice L') (hint : L' ≤ cmHermitianDual H L') :
    let φV : V ≃ₗ[𝓞 E] (Fin n → E) := b₀.equivFun.restrictScalars (𝓞 E)
    let Λ' : Submodule (𝓞 E) (Fin n → E) := L'.map φV.toLinearMap
    let Λ'dual : Submodule (𝓞 E) (Fin n → E) := (cmHermitianDual H L').map φV.toLinearMap
    Λ'dual.FG ∧ Submodule.span E (Λ'dual : Set (Fin n → E)) = ⊤ ∧
      ∃ (b w : Module.Basis (Fin n) E (Fin n → E)) (J K : Fin n → Ideal (𝓞 E)) (M : ℕ),
        0 < M ∧ (∀ i, J i ≠ ⊥) ∧ (∀ i, K i ≠ ⊥) ∧
        (∀ x, x ∈ Λ' ↔ ∀ i, b.repr x i ∈ IsLocalization.coeSubmodule E (J i)) ∧
        (∀ x, x ∈ (M : 𝓞 E) • Λ'dual ↔ ∀ i, w.repr x i ∈ IsLocalization.coeSubmodule E (K i)) ∧
        ((M : 𝓞 E) • Λ'dual).FG ∧
        Submodule.span E (((M : 𝓞 E) • Λ'dual : Submodule (𝓞 E) (Fin n → E)) : Set (Fin n → E)) =
          ⊤ ∧
        |(Algebra.norm ℚ (Matrix.of ⇑b).det : ℝ)| * (∏ i, (Ideal.absNorm (J i) : ℝ)) *
          (|(Algebra.norm ℚ (Matrix.of ⇑w).det : ℝ)| * (∏ i, (Ideal.absNorm (K i) : ℝ))) =
          (M : ℝ) ^ (Module.finrank ℚ E * n) *
            (|(Algebra.norm ℚ (cmGramDet H hσ b₀ : F) : ℝ)|⁻¹) ^ 2 := by
  intro φV Λ' Λ'dual
  obtain ⟨hΛ'_fg, hΛ'_span⟩ := fg_and_span_map_of_isFullOELattice b₀ hfull
  obtain ⟨b, J, hJ, hmem⟩ := Submodule.exists_pseudoBasis (ι := Fin n) Λ' hΛ'_fg hΛ'_span (by simp)
  let G : Matrix (Fin n) (Fin n) E := cmGramMatrix H b₀
  let B_mat : Matrix (Fin n) (Fin n) E := Matrix.of ⇑b
  have hB_unit : IsUnit B_mat.det := by
    rw [show B_mat = ((Pi.basisFun E (Fin n)).toMatrix b)ᵀ by ext
                                                              rfl, Matrix.det_transpose]
    exact (Pi.basisFun E (Fin n)).isUnit_det b
  have hG_unit : IsUnit G.det := by
    change IsUnit (cmGramMatrix H b₀).det
    rw [← algebraMap_cmGramDet H hσ b₀]
    exact (cmGramDet H hσ b₀).isUnit.map (algebraMap F E)
  let P_mat : Matrix (Fin n) (Fin n) E := G * (B_mat.map σ.toRingHom)ᵀ
  have hP_unit : IsUnit P_mat.det := by
    dsimp only [P_mat]
    rw [Matrix.det_mul, Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hG_unit.mul (hB_unit.map σ.toRingHom)
  let W_mat : Matrix (Fin n) (Fin n) E := P_mat⁻¹
  have hW_mul : W_mat * G * (B_mat.map σ.toRingHom)ᵀ = 1 := by
    dsimp only [W_mat]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hP_unit]
  have hW_det_eq : W_mat.det * G.det * σ B_mat.det = 1 := by
    have hd := congrArg Matrix.det hW_mul
    rwa [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det, Matrix.det_one] at hd
  have hW_unit : IsUnit W_mat.det :=
    IsUnit.of_mul_eq_one (G.det * σ B_mat.det) (by linear_combination hW_det_eq)
  let w : Module.Basis (Fin n) E (Fin n → E) := (Pi.basisFun E (Fin n)).map
    (Matrix.toLinearEquiv (Pi.basisFun E (Fin n)) W_matᵀ (by rwa [Matrix.det_transpose]))
  have hw_apply : ∀ i j : Fin n, w i j = W_mat i j := fun i j ↦ by
    change (Matrix.toLin' W_matᵀ) (Pi.basisFun E (Fin n) i) j = W_mat i j
    simp [Matrix.mulVec, dotProduct, Pi.basisFun_apply, Pi.single_apply]
  have hw_mat : Matrix.of ⇑w = W_mat := by
    ext i j
    exact hw_apply i j
  have hpair_wb : ∀ i k : Fin n,
      H.form (b₀.equivFun.symm (w i)) (b₀.equivFun.symm (b k)) = if i = k then 1 else 0 := by
    intro i k
    have h1 : b₀.equivFun.symm (w i) = ∑ r : Fin n, w i r • b₀ r :=
      b₀.equivFun.injective (by simp [map_sum, map_smul])
    have h2 : b₀.equivFun.symm (b k) = ∑ s : Fin n, b k s • b₀ s :=
      b₀.equivFun.injective (by simp [map_sum, map_smul])
    rw [h1, h2, map_sum H.form, LinearMap.sum_apply]
    simp_rw [H.form_smul_left, map_sum, H.form_smul_right, Finset.mul_sum]
    have hentry := congrFun (congrFun hW_mul i) k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.one_apply]
      at hentry
    rw [← hentry, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hw_apply]
    dsimp only [G, B_mat, cmGramMatrix_apply, Matrix.of_apply]
    change _ = _ * σ _
    ring
  have hform_repr : ∀ (x : Fin n → E) (c : E) (k : Fin n),
      H.form (b₀.equivFun.symm x) (b₀.equivFun.symm (c • b k)) = σ c * w.repr x k := fun x c k ↦ by
    conv_lhs => rw [← w.sum_repr x]
    rw [map_sum b₀.equivFun.symm, b₀.equivFun.symm.map_smul c (b k), map_sum H.form,
      LinearMap.sum_apply,
      Finset.sum_eq_single k
        (fun i _ hik ↦ by
          rw [b₀.equivFun.symm.map_smul (w.repr x i) (w i), H.form_smul_left, H.form_smul_right,
            hpair_wb i k, ite_eq_right hik, mul_zero, mul_zero])
        (fun hk ↦ (hk (Finset.mem_univ k)).elim),
      b₀.equivFun.symm.map_smul (w.repr x k) (w k), H.form_smul_left, H.form_smul_right,
      hpair_wb k k, ite_eq_left rfl, mul_one, mul_comm]
  let τ : 𝓞 E ≃+* 𝓞 E := NumberField.RingOfIntegers.mapAlgEquiv σ
  have hτ_coe : ∀ r : 𝓞 E, (τ r : E) = σ (r : E) := fun _ ↦ rfl
  let J' : Fin n → Ideal (𝓞 E) := fun k ↦ Ideal.map τ.toRingHom (J k)
  have hJ'_ne : ∀ k : Fin n, J' k ≠ ⊥ := fun k ↦
    (Ideal.map_eq_bot_iff_of_injective τ.injective).not.mpr (hJ k)
  have hdual_mem : ∀ x : Fin n → E,
      x ∈ Λ'dual ↔ ∀ k : Fin n, ∀ r ∈ J' k, ∃ s : 𝓞 E, (s : E) = (r : E) * w.repr x k := fun x ↦ by
    constructor
    · rintro ⟨v, hv, rfl⟩ k
      let A_k : Ideal (𝓞 E) :=
        { carrier := {r : 𝓞 E | ∃ s : 𝓞 E, (s : E) = (r : E) * w.repr (φV v) k}
          zero_mem' := ⟨0, by simp⟩
          add_mem' := fun ⟨a, ha⟩ ⟨b_el, hb⟩ ↦ ⟨a + b_el, by push_cast
                                                             linear_combination ha + hb⟩
          smul_mem' := fun d _ ⟨a, ha⟩ ↦
            ⟨d * a, by rw [smul_eq_mul]
                       push_cast
                       linear_combination (d : E) * ha⟩ }
      refine fun r hr ↦ show r ∈ A_k from Ideal.map_le_iff_le_comap.mpr (fun c hc ↦ ?_) hr
      change ∃ s : 𝓞 E, (s : E) = (τ c : E) * w.repr (φV v) k
      rw [hτ_coe, ← hform_repr (φV v) (c : E) k,
        show b₀.equivFun.symm (φV v) = v from b₀.equivFun.symm_apply_apply v]
      obtain ⟨u, hu, hu_eq⟩ : (c : E) • b k ∈ Λ' := (hmem _).mpr fun j ↦ by
        rw [map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
        split_ifs with hkj
        · subst hkj
          exact (IsLocalization.mem_coeSubmodule E (J k)).mpr ⟨c, hc, rfl⟩
        · exact Submodule.zero_mem _
      rw [show b₀.equivFun.symm ((c : E) • b k) = u by
        rw [← hu_eq]
        exact b₀.equivFun.symm_apply_apply u]
      exact hv u hu
    · intro hx
      refine ⟨b₀.equivFun.symm x, fun u hu ↦ ?_, b₀.equivFun.apply_symm_apply x⟩
      choose c hc hce using (hmem (φV u)).mp ⟨u, hu, rfl⟩
      have h1 : b₀.equivFun u = ∑ k : Fin n, (c k : E) • b k := by
        conv_lhs => change φV u
        rw [← b.sum_repr (φV u)]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [← hce k, Algebra.linearMap_apply, RingOfIntegers.coe_eq_algebraMap]
      rw [show u = ∑ k : Fin n, b₀.equivFun.symm ((c k : E) • b k) by
        rw [← b₀.equivFun.symm_apply_apply u, h1, map_sum], map_sum]
      refine (algebraMap (𝓞 E) E).range.sum_mem fun k _ ↦ ?_
      rw [hform_repr x (c k : E) k, ← hτ_coe]
      exact hx k (τ (c k)) (Ideal.mem_map_of_mem τ.toRingHom (hc k))
  let M : ℕ := ∏ k : Fin n, Ideal.absNorm (J' k)
  have hM_ne : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦
    mt Ideal.absNorm_eq_zero_iff.mp (hJ'_ne k)
  have hM_pos : 0 < M := Nat.pos_of_ne_zero hM_ne
  have hM_mem : ∀ k : Fin n, (M : 𝓞 E) ∈ J' k := fun k ↦ by
    obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem (fun i ↦ Ideal.absNorm (J' i)) (Finset.mem_univ k)
    rw [show (M : 𝓞 E) = (Ideal.absNorm (J' k) : 𝓞 E) * (q : 𝓞 E) by exact_mod_cast hq]
    exact (J' k).mul_mem_right _ (Ideal.absNorm_mem (J' k))
  choose K hK_eq using fun k ↦ exists_eq_mul_right_of_dvd
    (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem (J' k)).mpr (hM_mem k)))
  have hspanM_ne : Ideal.span {(M : 𝓞 E)} ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hM_ne)
  have hK_ne : ∀ k : Fin n, K k ≠ ⊥ := fun k h0 ↦ hspanM_ne (by rw [hK_eq k, h0, Ideal.mul_bot])
  let Λ'M : Submodule (𝓞 E) (Fin n → E) := (M : 𝓞 E) • Λ'dual
  have hM_coe_ne : (M : E) ≠ 0 := Nat.cast_ne_zero.mpr hM_ne
  have hΛ'M_mem : ∀ z : Fin n → E,
      z ∈ Λ'M ↔ ∀ k : Fin n, w.repr z k ∈ IsLocalization.coeSubmodule E (K k) := fun z ↦ by
    constructor
    · intro hz k
      obtain ⟨x, hx, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists z (M : 𝓞 E) Λ'dual).mp hz
      obtain ⟨s, hs⟩ := (hdual_mem x).mp hx k (M : 𝓞 E) (hM_mem k)
      rw [show w.repr ((M : 𝓞 E) • x) k = (s : E) by
        rw [← algebraMap_smul E (M : 𝓞 E) x, map_smul, Finsupp.coe_smul, Pi.smul_apply,
          smul_eq_mul, ← hs], IsLocalization.mem_coeSubmodule]
      refine ⟨s, ?_, rfl⟩
      have hmul_le : J' k * Ideal.span {s} ≤ J' k * K k := by
        rw [← hK_eq k, Ideal.mul_le]
        intro r hr b_el hb
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
        obtain ⟨t, ht⟩ := (hdual_mem x).mp hx k r hr
        have h_inj := IsFractionRing.injective (𝓞 E) E
          (show algebraMap (𝓞 E) E (r * (s * c)) = algebraMap (𝓞 E) E ((M : 𝓞 E) * (t * c)) by
            simp only [map_mul, hs, ht]
            ring)
        exact Ideal.mem_span_singleton.mpr ⟨t * c, by linear_combination h_inj⟩
      exact (Ideal.span_singleton_le_iff_mem (K k)).mp (Ideal.dvd_iff_le.mp
        ((mul_dvd_mul_iff_left (hJ'_ne k)).mp (Ideal.dvd_iff_le.mpr hmul_le)))
    · intro hz
      choose s hs hse using fun k ↦ (IsLocalization.mem_coeSubmodule E (K k)).mp (hz k)
      let x : Fin n → E := (M : E)⁻¹ • z
      have hx_dual : x ∈ Λ'dual := (hdual_mem x).mpr fun k r hr ↦ by
        obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (hK_eq k ▸ Ideal.mul_mem_mul hr (hs k))
        have htE : (r : E) * (s k : E) = (M : E) * (t : E) := by
          simpa [map_mul] using congrArg (algebraMap (𝓞 E) E) ht
        refine ⟨t, ?_⟩
        rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ← hse k]
        calc (t : E) = (M : E)⁻¹ * ((M : E) * (t : E)) := (inv_mul_cancel_left₀ hM_coe_ne _).symm
          _ = (r : E) * ((M : E)⁻¹ * (s k : E)) := by
              rw [← htE]
              ring
      refine (Submodule.mem_smul_pointwise_iff_exists z (M : 𝓞 E) Λ'dual).mpr ⟨x, hx_dual, ?_⟩
      ext1 i
      change ((M : 𝓞 E) : E) * ((M : E)⁻¹ * z i) = z i
      rw [RingOfIntegers.coe_eq_algebraMap, map_natCast, mul_inv_cancel_left₀ hM_coe_ne]
  have hdual_fg : Λ'dual.FG := by
    let S_dual := Submodule.span (𝓞 E) (Set.range fun k : Fin n ↦ (M : E)⁻¹ • w k)
    have : IsNoetherian (𝓞 E) S_dual := isNoetherian_of_fg_of_noetherian _
      (Submodule.fg_span (Set.finite_range fun k : Fin n ↦ (M : E)⁻¹ • w k))
    have hle : Λ'dual ≤ S_dual := fun x hx ↦ by
      have hMx : (M : 𝓞 E) • x ∈ Λ'M := Submodule.smul_mem_pointwise_smul x (M : 𝓞 E) Λ'dual hx
      choose s _ hse using fun k ↦
        (IsLocalization.mem_coeSubmodule E (K k)).mp ((hΛ'M_mem _).mp hMx k)
      have hMx_eq : (M : 𝓞 E) • x = ∑ k : Fin n, (s k : E) • w k := by
        conv_lhs => rw [← w.sum_repr ((M : 𝓞 E) • x)]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← hse k]
      rw [show x = ∑ k : Fin n, s k • ((M : E)⁻¹ • w k) by
        calc x = (M : E)⁻¹ • ((M : 𝓞 E) • x) := by
              rw [← algebraMap_smul E (M : 𝓞 E), map_natCast, inv_smul_smul₀ hM_coe_ne]
          _ = ∑ k : Fin n, s k • ((M : E)⁻¹ • w k) := by
              rw [hMx_eq, Finset.smul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by
                rw [← algebraMap_smul E (s k), RingOfIntegers.coe_eq_algebraMap, smul_comm]]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    exact Submodule.FG.of_le_of_isNoetherian hle
  have hdual_span : Submodule.span E (Λ'dual : Set (Fin n → E)) = ⊤ :=
    eq_top_iff.mpr (hΛ'_span.symm.le.trans (Submodule.span_mono (Submodule.map_mono hint)))
  have hΛ'M_fg : Λ'M.FG := by
    let S_M := Submodule.span (𝓞 E) (Set.range w)
    have : IsNoetherian (𝓞 E) S_M :=
      isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span (Set.finite_range w))
    have hle : Λ'M ≤ S_M := fun z hz ↦ by
      choose s _ hse using fun k ↦
        (IsLocalization.mem_coeSubmodule E (K k)).mp ((hΛ'M_mem z).mp hz k)
      rw [show z = ∑ k : Fin n, s k • w k by
        conv_lhs => rw [← w.sum_repr z]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [← algebraMap_smul E (s k), hse k]]
      exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    exact Submodule.FG.of_le_of_isNoetherian hle
  have hΛ'M_span : Submodule.span E (Λ'M : Set (Fin n → E)) = ⊤ :=
    eq_top_iff.mpr <| hdual_span.symm.le.trans <| Submodule.span_le.mpr fun x hx ↦ by
      rw [show x = (M : E)⁻¹ • ((M : 𝓞 E) • x) by
        rw [← algebraMap_smul E (M : 𝓞 E), map_natCast, inv_smul_smul₀ hM_coe_ne]]
      exact Submodule.smul_mem _ _
        (Submodule.subset_span (Submodule.smul_mem_pointwise_smul x (M : 𝓞 E) Λ'dual hx))
  have hnorm_KJ : (∏ k : Fin n, (Ideal.absNorm (K k) : ℝ)) *
      (∏ k : Fin n, (Ideal.absNorm (J k) : ℝ)) = (M : ℝ) ^ (Module.finrank ℚ E * n) := by
    have hrhs : ((M : ℝ) ^ Module.finrank ℚ E) ^ n =
        ∏ _k : Fin n, (M : ℝ) ^ Module.finrank ℚ E := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.prod_mul_distrib, pow_mul, hrhs]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hk_norm : Ideal.absNorm (J' k) * Ideal.absNorm (K k) =
        Ideal.absNorm (Ideal.span {(M : 𝓞 E)}) := by rw [← map_mul Ideal.absNorm, ← hK_eq k]
    rw [absNorm_map_ringEquiv τ (J k), Ideal.absNorm_span_singleton, Algebra.norm_natCast,
      Int.natAbs_pow, Int.natAbs_natCast, RingOfIntegers.rank E] at hk_norm
    exact_mod_cast (mul_comm (Ideal.absNorm (J k)) (Ideal.absNorm (K k))).symm.trans hk_norm
  have hnorm_BW : |(Algebra.norm ℚ B_mat.det : ℝ)| * |(Algebra.norm ℚ W_mat.det : ℝ)| =
      (|(Algebra.norm ℚ (cmGramDet H hσ b₀ : F) : ℝ)|⁻¹) ^ 2 := by
    have h1 := congrArg (Algebra.norm ℚ) hW_det_eq
    have hσ_eq : σ B_mat.det = (σ.restrictScalars ℚ) B_mat.det := rfl
    rw [map_mul, map_mul, map_one, hσ_eq, Algebra.norm_eq_of_algEquiv (σ.restrictScalars ℚ),
      show Algebra.norm ℚ G.det = (Algebra.norm ℚ (cmGramDet H hσ b₀ : F)) ^ 2 by
        rw [← algebraMap_cmGramDet H hσ b₀, ← Algebra.norm_norm (S := F),
          Algebra.norm_algebraMap, Algebra.IsQuadraticExtension.finrank_eq_two F E, map_pow]] at h1
    have hcast : (Algebra.norm ℚ W_mat.det : ℝ) *
        (Algebra.norm ℚ (cmGramDet H hσ b₀ : F) : ℝ) ^ 2 *
        (Algebra.norm ℚ B_mat.det : ℝ) = 1 := by exact_mod_cast h1
    have habs := congrArg abs hcast
    rw [abs_mul, abs_mul, abs_pow, abs_one] at habs
    have hdetF_ne : |(Algebra.norm ℚ (cmGramDet H hσ b₀ : F) : ℝ)| ≠ 0 :=
      abs_ne_zero.mpr <| Rat.cast_ne_zero.mpr <|
        Algebra.norm_ne_zero_iff.mpr (Units.ne_zero (cmGramDet H hσ b₀))
    field_simp [hdetF_ne]
    linear_combination habs
  refine ⟨hdual_fg, hdual_span, b, w, J, K, M, hM_pos, hJ, hK_ne, hmem, hΛ'M_mem, hΛ'M_fg,
    hΛ'M_span, ?_⟩
  rw [hw_mat]
  dsimp only [B_mat] at hnorm_BW
  linear_combination (∏ i, (Ideal.absNorm (J i) : ℝ)) * (∏ i, (Ideal.absNorm (K i) : ℝ)) *
      hnorm_BW + |(Algebra.norm ℚ (cmGramDet H hσ b₀ : F) : ℝ)|⁻¹ ^ 2 * hnorm_KJ

/-- **Side-A Product-Disc Lattice-Coset Asymptotic**: for a totally positive-definite CM Hermitian
space `(V, H)` of rank `n ≥ 1` over `E / F`, full `𝓞 E`-lattices `L'₀ ≤ L' ≤ cmHermitianDual H L'`,
and shift `x₀ : V`, the normalized count of `z ∈ L'₀` in the product-disc `w (Q_H (x₀ + z)) ≤ m²`
converges as `m → ∞` to `(N_sub * √N_dual)⁻¹ * ((2π)^n / n!)^[F : ℚ] * |discr E|^(-n / 2)`. -/
theorem tendsto_card_productDisc_coset_div_pow {F E V : Type*}
    [Field F] [NumberField F] [IsTotallyReal F] [Field E] [NumberField E] [IsTotallyComplex E]
    [Algebra F E] [Algebra.IsQuadraticExtension F E] {σ : E ≃ₐ[F] E} (hσ : σ ≠ 1)
    [AddCommGroup V] [Module E V] [Module F V] [IsScalarTower F E V]
    [Module (𝓞 E) V] [IsScalarTower (𝓞 E) E V]
    (H : CMHermitianSpace F E σ V) (hpos : H.IsTotallyPosDef)
    {n : ℕ} (hn1 : 1 ≤ n) (hn : Module.finrank E V = n)
    (L' : Submodule (𝓞 E) V) (hfull : IsFullOELattice L') (hint : L' ≤ cmHermitianDual H L')
    (L'₀ : Submodule (𝓞 E) V) (hsub : L'₀ ≤ L') (hfull₀ : IsFullOELattice L'₀) (x₀ : V) :
    let N_dual : ℕ := Nat.card (↥(cmHermitianDual H L') ⧸ L'.comap (cmHermitianDual H L').subtype)
    let N_sub : ℕ := Nat.card (↥L' ⧸ L'₀.comap L'.subtype)
    Filter.Tendsto
      (fun m : ℕ ↦
        ((Nat.card {z : L'₀ //
            ∀ w : InfinitePlace F, w (H.quadFForm (x₀ + z.1)) ≤ (m : ℝ) ^ 2} : ℕ) : ℝ) /
          ((m : ℝ) ^ (2 * n * Module.finrank ℚ F)))
      Filter.atTop
      (nhds
        (((N_sub : ℝ) * Real.sqrt (N_dual : ℝ))⁻¹ *
          ((2 * Real.pi) ^ n / (Nat.factorial n : ℝ)) ^ Module.finrank ℚ F *
          (((NumberField.discr E).natAbs : ℝ) ^ (-(n : ℝ) / 2)))) := by
  classical
  intro N_dual N_sub
  have : FiniteDimensional E V := finiteDimensional_of_isFullOELattice hfull
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  let b₀ : Module.Basis (Fin n) E V := (Module.finBasis E V).reindex (finCongr hn)
  let φV : V ≃ₗ[𝓞 E] (Fin n → E) := b₀.equivFun.restrictScalars (𝓞 E)
  let Λ' : Submodule (𝓞 E) (Fin n → E) := L'.map φV.toLinearMap
  let Λ'₀ : Submodule (𝓞 E) (Fin n → E) := L'₀.map φV.toLinearMap
  let Λ'dual : Submodule (𝓞 E) (Fin n → E) := (cmHermitianDual H L').map φV.toLinearMap
  obtain ⟨hΛ'_fg, hΛ'_span⟩ := fg_and_span_map_of_isFullOELattice b₀ hfull
  obtain ⟨hΛ'₀_fg, hΛ'₀_span⟩ := fg_and_span_map_of_isFullOELattice b₀ hfull₀
  obtain ⟨hdual_fg, hdual_span, b, w_b, J, K, M, hM_pos, hJ, hK_ne, hmem, hΛ'M_mem, hΛ'M_fg,
    hΛ'M_span, hnorm_id⟩ := exists_dual_pseudoBasis_and_norm_eq hσ H b₀ L' hfull hint
  let Λ'M : Submodule (𝓞 E) (Fin n → E) := (M : 𝓞 E) • Λ'dual
  have : DiscreteTopology Λ'.mixedImage := Submodule.discreteTopology_mixedImage_iff.mpr hΛ'_fg
  have : IsZLattice ℝ Λ'.mixedImage := Submodule.isZLattice_mixedImage hΛ'_span
  have : DiscreteTopology Λ'₀.mixedImage := Submodule.discreteTopology_mixedImage_iff.mpr hΛ'₀_fg
  have : IsZLattice ℝ Λ'₀.mixedImage := Submodule.isZLattice_mixedImage hΛ'₀_span
  have : DiscreteTopology Λ'dual.mixedImage :=
    Submodule.discreteTopology_mixedImage_iff.mpr hdual_fg
  have : IsZLattice ℝ Λ'dual.mixedImage := Submodule.isZLattice_mixedImage hdual_span
  have : DiscreteTopology Λ'M.mixedImage := Submodule.discreteTopology_mixedImage_iff.mpr hΛ'M_fg
  have : IsZLattice ℝ Λ'M.mixedImage := Submodule.isZLattice_mixedImage hΛ'M_span
  have hd_E : Module.finrank ℚ E = 2 * Module.finrank ℚ F := by
    rw [← Module.finrank_mul_finrank ℚ F E, Algebra.IsQuadraticExtension.finrank_eq_two F E,
      mul_comm]
  have hr2_E : nrComplexPlaces E = Module.finrank ℚ F := by
    have h := IsTotallyComplex.finrank E
    omega
  have hcard_infF : Fintype.card (InfinitePlace F) = Module.finrank ℚ F := by
    have h := card_eq_nrRealPlaces_add_nrComplexPlaces F
    rwa [IsTotallyReal.nrComplexPlaces_eq_zero F, add_zero, ← IsTotallyReal.finrank F] at h
  have hcard_infE : Fintype.card (InfinitePlace E) = Module.finrank ℚ F := by
    have h := card_eq_nrRealPlaces_add_nrComplexPlaces E
    rwa [IsTotallyComplex.nrRealPlaces_eq_zero E, zero_add, hr2_E] at h
  let ePlace : InfinitePlace E ≃ InfinitePlace F := Equiv.ofBijective
    (fun v ↦ v.comap (algebraMap F E)) ((Fintype.bijective_iff_surjective_and_card _).mpr
      ⟨InfinitePlace.comap_surjective (K := E), hcard_infE.trans hcard_infF.symm⟩)
  let eCplx : {v : InfinitePlace E // IsComplex v} ≃ InfinitePlace F :=
    (Equiv.subtypeUnivEquiv IsTotallyComplex.isComplex).trans ePlace
  have : IsEmpty {v : InfinitePlace E // IsReal v} :=
    ⟨fun ⟨v, hv⟩ ↦ not_isReal_iff_isComplex.mpr (IsTotallyComplex.isComplex v) hv⟩
  let eMixedToPi : (Fin n → mixedSpace E) ≃L[ℝ] (InfinitePlace F → Fin n → ℂ) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun y w i ↦ (y i).2 (eCplx.symm w)
        invFun := fun g i ↦ (isEmptyElim, fun vc ↦ g (eCplx vc) i)
        left_inv := fun y ↦ by
          ext1 i
          exact Prod.ext (funext fun vr ↦ isEmptyElim vr) (funext fun vc ↦ by simp)
        right_inv := fun g ↦ by
          ext w i
          simp
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let eCoord : (InfinitePlace F → ℂ) ≃ᵐ mixedSpace E :=
    (MeasurableEquiv.piCongrLeft (fun _ : InfinitePlace F ↦ ℂ) eCplx).symm.trans
      { toFun := fun c ↦ (isEmptyElim, c), invFun := Prod.snd, left_inv := fun _ ↦ rfl
        right_inv := fun p ↦ Prod.ext (funext fun vr ↦ isEmptyElim vr) rfl
        measurable_toFun := measurable_const.prodMk measurable_id
        measurable_invFun := measurable_snd }
  have hf1 : MeasurePreserving (fun p : ({v : InfinitePlace E // IsReal v} → ℝ) ×
      ({v : InfinitePlace E // IsComplex v} → ℂ) ↦ p.2) volume volume :=
    ⟨continuous_snd.measurable, Measure.ext fun A hA ↦ by
      rw [Measure.map_apply continuous_snd.measurable hA, ← Set.univ_prod,
        Measure.volume_eq_prod, Measure.prod_prod, MeasureTheory.volume_pi, Measure.pi_univ]
      simp⟩
  have heCoord_symm : MeasurePreserving eCoord.symm volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ ↦ ℂ) eCplx).comp hf1
  let eU1 := uncurryLinearEquiv (InfinitePlace F) (Fin n) ℂ
  have heU1_mp : MeasurePreserving eU1.toHomeomorph.toMeasurableEquiv volume volume :=
    measurePreserving_uncurry_pi (InfinitePlace F) (Fin n) ℂ
  let eSwapM : (InfinitePlace F → Fin n → ℂ) ≃ᵐ (Fin n → InfinitePlace F → ℂ) :=
    eU1.toHomeomorph.toMeasurableEquiv.symm.trans
      ((MeasurableEquiv.piCongrLeft (fun _ ↦ ℂ) (Equiv.prodComm _ _)).trans
        (uncurryLinearEquiv (Fin n) (InfinitePlace F) ℂ).toHomeomorph.toMeasurableEquiv)
  have heSwap_mp : MeasurePreserving eSwapM volume volume :=
    ((measurePreserving_uncurry_pi (Fin n) (InfinitePlace F) ℂ).comp
      (volume_measurePreserving_piCongrLeft (fun _ ↦ ℂ) (Equiv.prodComm _ _))).comp heU1_mp.symm
  let eSymmM : (InfinitePlace F → Fin n → ℂ) ≃ᵐ (Fin n → mixedSpace E) :=
    eSwapM.trans (MeasurableEquiv.piCongrRight fun _ : Fin n ↦ eCoord)
  have heSymm_mp : MeasurePreserving eSymmM volume volume :=
    (MeasureTheory.volume_preserving_pi fun _ : Fin n ↦ heCoord_symm.symm).comp heSwap_mp
  let gTotal : (((InfinitePlace F × Fin n) × Fin 2) → ℝ) ≃L[ℝ] (InfinitePlace F → Fin n → ℂ) :=
    ((uncurryLinearEquiv (InfinitePlace F × Fin n) (Fin 2) ℝ).trans
      (ContinuousLinearEquiv.piCongrRight fun _ ↦
        Complex.basisOneI.equivFun.toContinuousLinearEquiv.symm)).trans
      (uncurryLinearEquiv (InfinitePlace F) (Fin n) ℂ)
  have hgTotal_mp : MeasurePreserving gTotal volume volume :=
    (measurePreserving_uncurry_pi (InfinitePlace F) (Fin n) ℂ).comp
      ((MeasureTheory.volume_preserving_pi fun _ ↦ Complex.volume_preserving_equiv_pi.symm).comp
        (measurePreserving_uncurry_pi (InfinitePlace F × Fin n) (Fin 2) ℝ))
  let fReal : (((InfinitePlace F × Fin n) × Fin 2) → ℝ) ≃L[ℝ] (Fin n → mixedSpace E) :=
    gTotal.trans eMixedToPi.symm
  have hfReal_eq : (fReal : (((InfinitePlace F × Fin n) × Fin 2) → ℝ) → (Fin n → mixedSpace E)) =
      eSymmM ∘ gTotal := by
    ext1 x
    ext1 i
    exact Prod.ext (funext fun vr ↦ isEmptyElim vr) (funext fun _ ↦ rfl)
  have hfReal_mp : MeasurePreserving fReal volume volume := by
    rw [hfReal_eq]
    exact heSymm_mp.comp hgTotal_mp
  have hcard_idx : Fintype.card ((InfinitePlace F × Fin n) × Fin 2) =
      2 * n * Module.finrank ℚ F := by
    rw [Fintype.card_prod, Fintype.card_prod, hcard_infF, Fintype.card_fin, Fintype.card_fin]
    ring
  let vOf : InfinitePlace F → InfinitePlace E := fun w ↦ (eCplx.symm w).1
  have hvOf_comap : ∀ w : InfinitePlace F, (vOf w).comap (algebraMap F E) = w :=
    ePlace.apply_symm_apply
  let Mw : InfinitePlace F → Matrix (Fin n) (Fin n) ℂ :=
    fun w ↦ ((cmGramMatrix H b₀).map (vOf w).embedding)ᵀ
  have hMw_pos : ∀ w : InfinitePlace F, (Mw w).PosDef :=
    fun w ↦ posDef_transpose_map_cmGramMatrix hσ H hpos hn b₀ (vOf w).embedding
  let Sw : InfinitePlace F → Set (Fin n → ℂ) := fun w ↦ {z | (star z ⬝ᵥ (Mw w *ᵥ z)).re ≤ 1}
  let SwOpen : InfinitePlace F → Set (Fin n → ℂ) := fun w ↦ {z | (star z ⬝ᵥ (Mw w *ᵥ z)).re < 1}
  let sPi : Set (InfinitePlace F → Fin n → ℂ) := Set.univ.pi Sw
  let sPiOpen : Set (InfinitePlace F → Fin n → ℂ) := Set.univ.pi SwOpen
  have hsPi_closed : IsClosed sPi :=
    isClosed_set_pi fun _ _ ↦ isClosed_le (by fun_prop) continuous_const
  have hsPiOpen_open : IsOpen sPiOpen :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_lt (by fun_prop) continuous_const
  have hsPiOpen_sub : sPiOpen ⊆ sPi := fun g hg w hw ↦ show _ ≤ (1 : ℝ) from le_of_lt (hg w hw)
  have hsPi_bdd : IsBounded sPi :=
    IsBounded.pi fun w ↦ (ellipsoid_volume_bounded_convex hn1 (hMw_pos w)).2.2.1
  have hsPi_conv : Convex ℝ sPi :=
    convex_pi fun w _ ↦ (ellipsoid_volume_bounded_convex hn1 (hMw_pos w)).2.2.2
  have h0_mem_open : (0 : InfinitePlace F → Fin n → ℂ) ∈ sPiOpen := fun _ _ ↦ by
    change (star (0 : Fin n → ℂ) ⬝ᵥ (Mw _ *ᵥ 0)).re < 1
    simp
  have hMw_det_re : ∀ w : InfinitePlace F, ((Mw w).det).re = w (cmGramDet H hσ b₀ : F) := fun w ↦ by
    have hdet_eq : (Mw w).det = (vOf w).embedding (algebraMap F E (cmGramDet H hσ b₀ : F)) := by
      dsimp only [Mw]
      rw [Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
        algebraMap_cmGramDet H hσ b₀]
    have him0 : ((Mw w).det).im = 0 := by
      rw [(hMw_pos w).1.det_eq_prod_eigenvalues]
      change (∏ i : Fin n, (((hMw_pos w).1.eigenvalues i : ℝ) : ℂ)).im = 0
      rw [← Complex.ofReal_prod, Complex.ofReal_im]
    have hnorm : ‖(Mw w).det‖ = ((Mw w).det).re := by
      conv_lhs => rw [← Complex.re_add_im (Mw w).det, him0]
      simp [abs_of_pos (exists_sq_eq_of_posDef hn1 (hMw_pos w)).1]
    rw [← hnorm, hdet_eq, InfinitePlace.norm_embedding_eq, ← InfinitePlace.comap_apply,
      hvOf_comap w]
  have hvol_sPi : volume sPi =
      ENNReal.ofReal ((Real.pi ^ n / (Nat.factorial n : ℝ)) ^ Module.finrank ℚ F *
        |(Algebra.norm ℚ (cmGramDet H hσ b₀ : F) : ℝ)|⁻¹) ∧ volume sPiOpen = volume sPi := by
    have h1 : volume sPi = ∏ w : InfinitePlace F, volume (Sw w) := by
      rw [MeasureTheory.volume_pi, Measure.pi_pi]
    have h2 : volume sPiOpen = ∏ w : InfinitePlace F, volume (SwOpen w) := by
      rw [MeasureTheory.volume_pi, Measure.pi_pi]
    refine ⟨?_, by
      rw [h1, h2]
      exact Finset.prod_congr rfl fun w _ ↦
        let hv := ellipsoid_volume_bounded_convex hn1 (hMw_pos w)
        hv.2.1.trans hv.1.symm⟩
    rw [h1, show (∏ w : InfinitePlace F, volume (Sw w)) = ∏ w : InfinitePlace F, ENNReal.ofReal
          ((Real.pi ^ n / (Nat.factorial n : ℝ)) * (w (cmGramDet H hσ b₀ : F))⁻¹) from
        Finset.prod_congr rfl fun w _ ↦ by
          rw [(ellipsoid_volume_bounded_convex hn1 (hMw_pos w)).1, hMw_det_re w],
      ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ by positivity),
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard_infF,
      Finset.prod_inv_distrib]
    congr 2
    rw [show ∏ w : InfinitePlace F, w (cmGramDet H hσ b₀ : F) =
        ∏ w : InfinitePlace F, w (cmGramDet H hσ b₀ : F) ^ mult w from
        Finset.prod_congr rfl fun w _ ↦ by rw [IsTotallyReal.mult_eq w, pow_one],
      InfinitePlace.prod_eq_abs_norm, Rat.cast_abs]
  have hsPi_front : volume (frontier sPi) = 0 := by
    have hsPi_fin : volume sPi ≠ ⊤ := hvol_sPi.1 ▸ ENNReal.ofReal_ne_top
    have hsub_fr : frontier sPi ⊆ sPi \ sPiOpen := fun x hx ↦
      ⟨hsPi_closed.closure_eq ▸ hx.1, fun h ↦ hx.2 (interior_maximal hsPiOpen_sub hsPiOpen_open h)⟩
    refine measure_mono_null hsub_fr ?_
    rw [measure_sdiff hsPiOpen_sub hsPiOpen_open.nullMeasurableSet
      (ne_top_of_le_ne_top hsPi_fin (measure_mono hsPiOpen_sub)), hvol_sPi.2, tsub_self]
  let sR : Set (((InfinitePlace F × Fin n) × Fin 2) → ℝ) := gTotal ⁻¹' sPi
  have hsR_bdd : IsBounded sR := isBounded_preimage_cle gTotal hsPi_bdd
  have hsR_meas : MeasurableSet sR :=
    hsPi_closed.measurableSet.preimage gTotal.continuous.measurable
  have hsR_conv : Convex ℝ sR := hsPi_conv.linear_preimage gTotal.toLinearMap
  have hsR_0 : (0 : ((InfinitePlace F × Fin n) × Fin 2) → ℝ) ∈ interior sR := by
    change (0 : _) ∈ interior (gTotal.toHomeomorph ⁻¹' sPi)
    rw [← gTotal.toHomeomorph.preimage_interior]
    exact interior_maximal hsPiOpen_sub hsPiOpen_open (by simpa using h0_mem_open)
  have hsR_front : volume (frontier sR) = 0 := by
    change volume (frontier (gTotal.toHomeomorph ⁻¹' sPi)) = 0
    rw [← gTotal.toHomeomorph.preimage_frontier]
    exact (hgTotal_mp.measure_preimage
      isClosed_frontier.measurableSet.nullMeasurableSet).trans hsPi_front
  let LR₀ := ZLattice.comap ℝ Λ'₀.mixedImage fReal.toLinearMap
  let LR := ZLattice.comap ℝ Λ'.mixedImage fReal.toLinearMap
  let LRdual := ZLattice.comap ℝ Λ'dual.mixedImage fReal.toLinearMap
  let LRM := ZLattice.comap ℝ Λ'M.mixedImage fReal.toLinearMap
  let piMixedE : (Fin n → E) →+ (Fin n → mixedSpace E) :=
    (LinearMap.piMap fun _ : Fin n ↦ (mixedEmbedding E).toIntAlgHom.toLinearMap).toAddMonoidHom
  let μV : V →+ (Fin n → mixedSpace E) := piMixedE.comp φV.toLinearMap.toAddMonoidHom
  let fRealAdd : (((InfinitePlace F × Fin n) × Fin 2) → ℝ) ≃+ (Fin n → mixedSpace E) :=
    fReal.toLinearEquiv.toAddEquiv
  let ψV : V →+ (((InfinitePlace F × Fin n) × Fin 2) → ℝ) :=
    fRealAdd.symm.toAddMonoidHom.comp μV
  have hψV_inj : Function.Injective ψV := fRealAdd.symm.injective.comp
    ((Function.Injective.piMap fun _ ↦ mixedEmbedding_injective E).comp φV.injective)
  have hLR_mem : ∀ (S : Submodule (𝓞 E) V) (x : ((InfinitePlace F × Fin n) × Fin 2) → ℝ),
      x ∈ ZLattice.comap ℝ (S.map φV.toLinearMap).mixedImage fReal.toLinearMap ↔
        ∃ v ∈ S, ψV v = x := fun S x ↦ by
    change fReal x ∈ (S.map φV.toLinearMap).mixedImage ↔ _
    rw [Submodule.mem_mixedImage]
    exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hfx⟩ ↦
      ⟨v, hv, fReal.injective ((fReal.apply_symm_apply (μV v)).trans hfx)⟩,
      fun ⟨v, hv, hvx⟩ ↦
        ⟨φV v, ⟨v, hv, rfl⟩, (fReal.apply_symm_apply (μV v)).symm.trans (congrArg fReal hvx)⟩⟩
  have hpos_at := (CMHermitianSpace.isTotallyPosDef_iff_forall_complexEmbedding H).mp hpos
  have hquad_iff : ∀ (v : V) (m : ℕ),
      (∀ w : InfinitePlace F, w (H.quadFForm v) ≤ (m : ℝ) ^ 2) ↔ ψV v ∈ (m : ℝ) • sR := by
    intro v m
    have hgψ : gTotal (ψV v) = eMixedToPi (μV v) := by
      change gTotal ((eMixedToPi.trans gTotal.symm) (μV v)) = eMixedToPi (μV v)
      exact gTotal.apply_symm_apply _
    have hcoord_w : ∀ w : InfinitePlace F,
        star (eMixedToPi (μV v) w) ⬝ᵥ (Mw w *ᵥ eMixedToPi (μV v) w) =
          (vOf w).embedding (H.form v v) ∧
        ((vOf w).embedding (H.form v v)).re = w (H.quadFForm v) := fun w ↦ by
      have hform_expand : H.form v v = ∑ i : Fin n, ∑ j : Fin n,
          σ (b₀.equivFun v i) * cmGramMatrix H b₀ j i * b₀.equivFun v j := by
        conv_lhs => rw [← b₀.sum_repr v]
        rw [map_sum H.form, LinearMap.sum_apply,
          show (∑ j : Fin n, H.form (b₀.repr v j • b₀ j) (∑ i : Fin n, b₀.repr v i • b₀ i)) =
            ∑ j : Fin n, ∑ i : Fin n, H.form (b₀.repr v j • b₀ j) (b₀.repr v i • b₀ i) from
            Finset.sum_congr rfl fun j _ ↦ map_sum _ _ _,
          Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [H.form_smul_left, H.form_smul_right, cmGramMatrix_apply, ← b₀.equivFun_apply]
        ring
      have hconj := cm_complexEmbedding_conj hσ (vOf w).embedding
      have hval_i : ∀ i : Fin n, eMixedToPi (μV v) w i = (vOf w).embedding (b₀.equivFun v i) :=
        fun i ↦ by
          change (mixedEmbedding E (b₀.equivFun v i)).2 (eCplx.symm w) = _
          rw [mixedEmbedding_apply_isComplex]
      have hlhs : star (eMixedToPi (μV v) w) ⬝ᵥ (Mw w *ᵥ eMixedToPi (μV v) w) =
          (vOf w).embedding (H.form v v) := by
        rw [hform_expand, map_sum]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply,
          RCLike.star_def, Mw, Matrix.transpose_apply, Matrix.map_apply, hval_i, map_sum, map_mul,
          hconj, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hquad_alg : H.form v v = algebraMap F E (H.quadFForm v) :=
        (H.algebraMap_quadFForm hσ v).symm
      have hnn : 0 ≤ ((vOf w).embedding (H.form v v)).re := by
        by_cases hv0 : v = 0
        · subst hv0
          simp
        · exact (hpos_at (vOf w).embedding v hv0).le
      have him0 : ((vOf w).embedding (H.form v v)).im = 0 :=
        H.im_complexEmbedding_form_self hσ (vOf w).embedding v
      have hnorm : ‖(vOf w).embedding (H.form v v)‖ = ((vOf w).embedding (H.form v v)).re := by
        conv_lhs => rw [← Complex.re_add_im ((vOf w).embedding (H.form v v)), him0]
        simp [abs_of_nonneg hnn]
      exact ⟨hlhs, by rw [← hnorm, hquad_alg, InfinitePlace.norm_embedding_eq,
        ← InfinitePlace.comap_apply, hvOf_comap w]⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · simp only [Nat.cast_zero, zero_pow two_ne_zero]
      constructor
      · intro hall
        have hv0 : v = 0 := by
          by_contra hv_ne
          obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace F))
          linarith [hpos_at (vOf w₀).embedding v hv_ne, (hcoord_w w₀).2, hall w₀]
        subst hv0
        exact ⟨0, interior_subset hsR_0, by simp⟩
      · rintro ⟨u, -, hu0⟩
        simp only [zero_smul] at hu0
        have hv0 : v = 0 := hψV_inj (by simpa using hu0.symm)
        subst hv0
        intro _
        simp
    · have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
      refine ⟨fun hall ↦ ⟨(m : ℝ)⁻¹ • ψV v, fun w _ ↦ ?_, smul_inv_smul₀ hm_r.ne' _⟩,
        fun ⟨u, hu, huv⟩ w ↦ ?_⟩
      · change (star (gTotal ((m : ℝ)⁻¹ • ψV v) w) ⬝ᵥ (Mw w *ᵥ gTotal ((m : ℝ)⁻¹ • ψV v) w)).re ≤ 1
        rw [map_smul, hgψ]
        change (star ((m : ℝ)⁻¹ • eMixedToPi (μV v) w) ⬝ᵥ
          (Mw w *ᵥ ((m : ℝ)⁻¹ • eMixedToPi (μV v) w))).re ≤ 1
        rw [Matrix.mulVec_smul, dotProduct_smul, star_smul, star_trivial, smul_dotProduct,
          smul_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, (hcoord_w w).1, (hcoord_w w).2, ← sq, inv_pow]
        exact (inv_mul_le_iff₀ (pow_pos hm_r 2)).mpr (by simpa [mul_one] using hall w)
      · have hgu : gTotal (ψV v) = (m : ℝ) • gTotal u := by rw [← huv, map_smul]
        have huw : (star (gTotal u w) ⬝ᵥ (Mw w *ᵥ gTotal u w)).re ≤ 1 := hu w (Set.mem_univ w)
        rw [← (hcoord_w w).2, ← (hcoord_w w).1, ← hgψ, hgu]
        change (star ((m : ℝ) • gTotal u w) ⬝ᵥ (Mw w *ᵥ ((m : ℝ) • gTotal u w))).re ≤ (m : ℝ) ^ 2
        rw [Matrix.mulVec_smul, dotProduct_smul, star_smul, star_trivial, smul_dotProduct,
          smul_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero]
        nlinarith [mul_self_nonneg (m : ℝ), huw]
  have hcard_eq : ∀ m : ℕ,
      Nat.card {z : L'₀ // ∀ w : InfinitePlace F, w (H.quadFForm (x₀ + z.1)) ≤ (m : ℝ) ^ 2} =
        Nat.card {y : LR₀ //
          (y : ((InfinitePlace F × Fin n) × Fin 2) → ℝ) + ψV x₀ ∈ (m : ℝ) • sR} :=
    fun m ↦ Nat.card_congr
      { toFun := fun z ↦
          ⟨⟨ψV z.1, (hLR_mem L'₀ _).mpr ⟨z.1, z.1.2, rfl⟩⟩, by
            have := (hquad_iff (x₀ + z.1) m).mp z.2
            rwa [map_add, add_comm] at this⟩
        invFun := fun y ↦
          let hv := (hLR_mem L'₀ y.1.1).mp y.1.2
          ⟨⟨Classical.choose hv, (Classical.choose_spec hv).1⟩, by
            refine (hquad_iff (x₀ + Classical.choose hv) m).mpr ?_
            rw [map_add, (Classical.choose_spec hv).2, add_comm]
            exact y.2⟩
        left_inv := fun z ↦ Subtype.ext <| Subtype.ext <| hψV_inj <|
          (Classical.choose_spec
            ((hLR_mem L'₀ (ψV z.1)).mp ((hLR_mem L'₀ _).mpr ⟨z.1, z.1.2, rfl⟩))).2
        right_inv := fun y ↦ Subtype.ext <| Subtype.ext <|
          (Classical.choose_spec ((hLR_mem L'₀ y.1.1).mp y.1.2)).2 }
  have : Nonempty ((InfinitePlace F × Fin n) × Fin 2) :=
    ⟨((Classical.arbitrary (InfinitePlace F), ⟨0, hn1⟩), 0)⟩
  have htend := card_productDisc_shifted_tendsto_pi LR₀ hsR_bdd hsR_meas hsR_conv hsR_0 hsR_front
    (ψV x₀)
  rw [hcard_idx] at htend
  have hsR_vol : volume.real sR =
      (Real.pi ^ n / (Nat.factorial n : ℝ)) ^ Module.finrank ℚ F *
        |(Algebra.norm ℚ (cmGramDet H hσ b₀ : F) : ℝ)|⁻¹ := by
    rw [measureReal_def,
      hgTotal_mp.measure_preimage hsPi_closed.measurableSet.nullMeasurableSet, hvol_sPi.1,
      ENNReal.toReal_ofReal (by positivity)]
  have hcov_LR_eq : ZLattice.covolume LR = ZLattice.covolume Λ'.mixedImage :=
    ZLattice.covolume_comap Λ'.mixedImage volume volume hfReal_mp
  have hcov_LRM_eq : ZLattice.covolume LRM = ZLattice.covolume Λ'M.mixedImage :=
    ZLattice.covolume_comap Λ'M.mixedImage volume volume hfReal_mp
  have hrel_index : ∀ {S₁ S₂ : Submodule (𝓞 E) V}, S₁ ≤ S₂ →
      (ZLattice.comap ℝ (S₁.map φV.toLinearMap).mixedImage fReal.toLinearMap).toAddSubgroup.relIndex
        (ZLattice.comap ℝ (S₂.map φV.toLinearMap).mixedImage fReal.toLinearMap).toAddSubgroup =
        Nat.card (↥S₂ ⧸ S₁.comap S₂.subtype) := by
    intro S₁ S₂ _
    let A₁ := (ZLattice.comap ℝ (S₁.map φV.toLinearMap).mixedImage fReal.toLinearMap).toAddSubgroup
    let A₂ := (ZLattice.comap ℝ (S₂.map φV.toLinearMap).mixedImage fReal.toLinearMap).toAddSubgroup
    let g_hom : S₂ →+ A₂ :=
      { toFun := fun v ↦ ⟨ψV v.1, (hLR_mem S₂ _).mpr ⟨v.1, v.2, rfl⟩⟩
        map_zero' := Subtype.ext (map_zero ψV)
        map_add' := fun u v ↦ Subtype.ext (map_add ψV u.1 v.1) }
    let e_add : S₂ ≃+ A₂ := AddEquiv.ofBijective g_hom
      ⟨fun _ _ h ↦ Subtype.ext (hψV_inj (congrArg Subtype.val h)),
       fun y ↦
           let ⟨v, hv, hvy⟩ := (hLR_mem S₂ y.1).mp y.2
           ⟨⟨v, hv⟩, Subtype.ext hvy⟩⟩
    have hker : ((QuotientAddGroup.mk' (A₁.addSubgroupOf A₂)).comp e_add.toAddMonoidHom).ker =
        (S₁.comap S₂.subtype).toAddSubgroup := by
      ext u
      simp only [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply,
        QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
      change ψV u.1 ∈ A₁ ↔ u.1 ∈ S₁
      exact ⟨fun h ↦ by
        obtain ⟨v, hv, hvu⟩ := (hLR_mem S₁ _).mp h
        rwa [← hψV_inj hvu],
        fun hu ↦ (hLR_mem S₁ _).mpr ⟨u.1, hu, rfl⟩⟩
    rw [AddSubgroup.relIndex]
    change Nat.card (A₂ ⧸ A₁.addSubgroupOf A₂) =
      Nat.card (↥S₂ ⧸ (S₁.comap S₂.subtype).toAddSubgroup)
    exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective
      ((QuotientAddGroup.mk' (A₁.addSubgroupOf A₂)).comp e_add.toAddMonoidHom)
      ((QuotientAddGroup.mk'_surjective _).comp e_add.surjective)).symm.toEquiv).trans
      (Nat.card_congr (QuotientAddGroup.quotientAddEquivOfEq hker).toEquiv)
  have hLR₀_le_LR : LR₀ ≤ LR := fun x hx ↦
    let ⟨v, hv, hvx⟩ := (hLR_mem L'₀ x).mp hx
    (hLR_mem L' _).mpr ⟨v, hsub hv, hvx⟩
  have hLR_le_dual : LR ≤ LRdual := fun x hx ↦
    let ⟨v, hv, hvx⟩ := (hLR_mem L' x).mp hx
    (hLR_mem (cmHermitianDual H L') _).mpr ⟨v, hint hv, hvx⟩
  have hdiv_sub := ZLattice.covolume_div_covolume_eq_relIndex LR₀ LR hLR₀_le_LR
  rw [hrel_index hsub] at hdiv_sub
  have hdiv_dual := ZLattice.covolume_div_covolume_eq_relIndex LR LRdual hLR_le_dual
  rw [hrel_index hint] at hdiv_dual
  have hsmul_coord : ∀ (x_e : Fin n → E) (i : Fin n),
      mixedEmbedding E (((M : 𝓞 E) • x_e) i) = (M : ℝ) • mixedEmbedding E (x_e i) := fun x_e i ↦ by
    rw [show (((M : 𝓞 E) • x_e) i) = (M : E) * x_e i by
      rw [Pi.smul_apply, ← algebraMap_smul E (M : 𝓞 E), map_natCast, smul_eq_mul],
      map_mul, map_natCast]
    rfl
  have hLRM_smul : ∀ y : ((InfinitePlace F × Fin n) × Fin 2) → ℝ,
      y ∈ LRM ↔ ∃ x ∈ LRdual, (M : ℝ) • x = y := fun y ↦
    ⟨fun hy ↦ by
      obtain ⟨u, hu, huy⟩ := Submodule.mem_mixedImage.mp (by exact hy : fReal y ∈ Λ'M.mixedImage)
      obtain ⟨x_e, hx_e, rfl⟩ :=
        (Submodule.mem_smul_pointwise_iff_exists u (M : 𝓞 E) Λ'dual).mp hu
      refine ⟨fReal.symm (piMixedE x_e), ?_,
        fReal.injective (by rw [map_smul, fReal.apply_symm_apply, ← huy]
                            ext1 i
                            exact (hsmul_coord x_e i).symm)⟩
      change fReal (fReal.symm _) ∈ Λ'dual.mixedImage
      rw [fReal.apply_symm_apply]
      exact Submodule.mem_mixedImage.mpr ⟨x_e, hx_e, rfl⟩,
     fun ⟨x, hx, hxy⟩ ↦ by
      subst hxy
      obtain ⟨x_e, hx_e, hfx⟩ := Submodule.mem_mixedImage.mp
        (by exact hx : fReal x ∈ Λ'dual.mixedImage)
      exact Submodule.mem_mixedImage.mpr
        ⟨(M : 𝓞 E) • x_e, Submodule.smul_mem_pointwise_smul x_e (M : 𝓞 E) Λ'dual hx_e, by
          change _ = fReal ((M : ℝ) • x)
          rw [fReal.map_smul, ← hfx]
          ext1 i
          exact hsmul_coord x_e i⟩⟩
  have hcov_LRM_smul := covolume_smul_nat_pi LRdual hM_pos LRM hLRM_smul
  rw [hcard_idx] at hcov_LRM_smul
  have hcov_Λ' := Submodule.covolume_mixedImage_of_pseudoBasis b hJ hmem
  have hcov_Λ'M := Submodule.covolume_mixedImage_of_pseudoBasis w_b hK_ne hΛ'M_mem
  have hcov_intE : ZLattice.covolume (mixedEmbedding.integerLattice E) =
      (2 : ℝ) ^ (-(Module.finrank ℚ F : ℝ)) * Real.sqrt ((NumberField.discr E).natAbs : ℝ) := by
    rw [mixedEmbedding.covolume_integerLattice E, hr2_E, Real.rpow_neg two_pos.le,
      Real.rpow_natCast, inv_pow, Nat.cast_natAbs, Int.cast_abs]
  have hcov_LR_pos : 0 < ZLattice.covolume LR := ZLattice.covolume_pos LR volume
  have hcov_dual_pos : 0 < ZLattice.covolume LRdual := ZLattice.covolume_pos LRdual volume
  have hNdual_pos : (0 : ℝ) < N_dual := by
    rw [← hdiv_dual]
    exact div_pos hcov_LR_pos hcov_dual_pos
  have hM_pow_eq : (M : ℝ) ^ (Module.finrank ℚ E * n) = (M : ℝ) ^ (2 * n * Module.finrank ℚ F) := by
    congr 1
    rw [hd_E]
    ring
  have hprod_cov : ZLattice.covolume LR * ZLattice.covolume LRdual =
      (|(Algebra.norm ℚ (cmGramDet H hσ b₀ : F) : ℝ)|⁻¹) ^ 2 *
        ((2 : ℝ) ^ (-(Module.finrank ℚ F : ℝ)) *
          Real.sqrt ((NumberField.discr E).natAbs : ℝ)) ^ (2 * n) := by
    apply mul_left_cancel₀ (pow_pos (Nat.cast_pos.mpr hM_pos) (2 * n * Module.finrank ℚ F)).ne'
    calc (M : ℝ) ^ (2 * n * Module.finrank ℚ F) * (ZLattice.covolume LR * ZLattice.covolume LRdual)
        = ZLattice.covolume LR * ((M : ℝ) ^ (2 * n * Module.finrank ℚ F) *
            ZLattice.covolume LRdual) := by ring
      _ = ZLattice.covolume Λ'.mixedImage * ZLattice.covolume Λ'M.mixedImage := by
          rw [← hcov_LRM_smul, hcov_LR_eq, hcov_LRM_eq]
      _ = (|(Algebra.norm ℚ (Matrix.of ⇑b).det : ℝ)| * (∏ i, (Ideal.absNorm (J i) : ℝ)) *
            (|(Algebra.norm ℚ (Matrix.of ⇑w_b).det : ℝ)| * (∏ i, (Ideal.absNorm (K i) : ℝ)))) *
            (ZLattice.covolume (mixedEmbedding.integerLattice E)) ^ (2 * n) := by
          rw [hcov_Λ', hcov_Λ'M, Fintype.card_fin]
          ring
      _ = (M : ℝ) ^ (2 * n * Module.finrank ℚ F) *
            ((|(Algebra.norm ℚ (cmGramDet H hσ b₀ : F) : ℝ)|⁻¹) ^ 2 *
              ((2 : ℝ) ^ (-(Module.finrank ℚ F : ℝ)) *
                Real.sqrt ((NumberField.discr E).natAbs : ℝ)) ^ (2 * n)) := by
          rw [hnorm_id, hM_pow_eq, hcov_intE]
          ring
  have hLR_sq : (ZLattice.covolume LR) ^ 2 =
      (N_dual : ℝ) * (|(Algebra.norm ℚ (cmGramDet H hσ b₀ : F) : ℝ)|⁻¹) ^ 2 *
        (((2 : ℝ) ^ (-(Module.finrank ℚ F : ℝ)) *
          Real.sqrt ((NumberField.discr E).natAbs : ℝ)) ^ n) ^ 2 := by
    have h1 : ZLattice.covolume LR = (N_dual : ℝ) * ZLattice.covolume LRdual :=
      (div_eq_iff hcov_dual_pos.ne').mp hdiv_dual
    have h2 : (ZLattice.covolume LR) ^ 2 =
        (N_dual : ℝ) * (ZLattice.covolume LR * ZLattice.covolume LRdual) := by
      linear_combination ZLattice.covolume LR * h1
    rw [h2, hprod_cov, show 2 * n = n * 2 by ring, pow_mul, mul_assoc]
  have hLR_val : ZLattice.covolume LR =
      Real.sqrt (N_dual : ℝ) * |(Algebra.norm ℚ (cmGramDet H hσ b₀ : F) : ℝ)|⁻¹ *
        ((2 : ℝ) ^ (-(Module.finrank ℚ F : ℝ)) *
          Real.sqrt ((NumberField.discr E).natAbs : ℝ)) ^ n := by
    set R_rhs := Real.sqrt (N_dual : ℝ) * |(Algebra.norm ℚ (cmGramDet H hσ b₀ : F) : ℝ)|⁻¹ *
      ((2 : ℝ) ^ (-(Module.finrank ℚ F : ℝ)) * Real.sqrt ((NumberField.discr E).natAbs : ℝ)) ^ n
    have hsq_rhs : R_rhs ^ 2 = (ZLattice.covolume LR) ^ 2 := by
      dsimp only [R_rhs]
      rw [mul_pow, mul_pow, Real.sq_sqrt hNdual_pos.le, hLR_sq]
    exact eq_of_sq_eq_sq_of_nonneg hcov_LR_pos.le (by dsimp only [R_rhs]
                                                      positivity) hsq_rhs
  have hLR₀_val : ZLattice.covolume LR₀ = (N_sub : ℝ) * ZLattice.covolume LR :=
    (div_eq_iff hcov_LR_pos.ne').mp hdiv_sub
  have htarget_eq : volume.real sR / ZLattice.covolume LR₀ =
      ((N_sub : ℝ) * Real.sqrt (N_dual : ℝ))⁻¹ *
        ((2 * Real.pi) ^ n / (Nat.factorial n : ℝ)) ^ Module.finrank ℚ F *
        (((NumberField.discr E).natAbs : ℝ) ^ (-(n : ℝ) / 2)) := by
    have hdetF_pos : 0 < |(Algebra.norm ℚ (cmGramDet H hσ b₀ : F) : ℝ)| := abs_pos.mpr <|
      Rat.cast_ne_zero.mpr <| Algebra.norm_ne_zero_iff.mpr (Units.ne_zero (cmGramDet H hσ b₀))
    have hdisc_pos : 0 < ((NumberField.discr E).natAbs : ℝ) :=
      Nat.cast_pos.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero E))
    have hsqrt_pow : ((Real.sqrt ((NumberField.discr E).natAbs : ℝ)) ^ n)⁻¹ =
        ((NumberField.discr E).natAbs : ℝ) ^ (-(n : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hdisc_pos.le,
        ← Real.rpow_neg hdisc_pos.le]
      congr 1
      ring
    have h2_pow : (((2 : ℝ) ^ (-(Module.finrank ℚ F : ℝ))) ^ n)⁻¹ =
        ((2 : ℝ) ^ n) ^ Module.finrank ℚ F := by
      rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_pow, inv_inv, pow_right_comm]
    rw [hsR_vol, hLR₀_val, hLR_val, mul_pow ((2 : ℝ) ^ (-(Module.finrank ℚ F : ℝ))) _ n,
      div_eq_mul_inv]
    simp only [mul_inv, inv_inv]
    rw [hsqrt_pow, h2_pow, mul_pow 2 Real.pi n, div_pow, div_pow, mul_pow]
    exact (fun (P F_fac D N1 N2 P2 D_e : ℝ) (_ : F_fac ≠ 0) (_ : D ≠ 0) ↦
      show P / F_fac * D⁻¹ * (N1 * (N2 * D * (P2 * D_e))) = N1 * N2 * (P2 * P / F_fac) * D_e by
        field_simp) _ _ _ _ _ _ _
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne')) hdetF_pos.ne'
  rw [← htarget_eq]
  exact htend.congr fun m ↦ by rw [hcard_eq m]

end SideAProductDiscAsymptotic



/-- Rewrites a `finsum` over a finite set subtype `S` as a `Finset.sum` over `hS.toFinset`. -/
theorem finsum_set_eq_sum_toFinset {α β : Type*} [AddCommMonoid β]
    {S : Set α} (hS : S.Finite) (f : α → β) : (∑ᶠ x : S, f x.1) = ∑ x ∈ hS.toFinset, f x := by
  have : Fintype S := hS.fintype
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_bij (fun x _ ↦ x.1) (fun x _ ↦ hS.mem_toFinset.mpr x.2)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, hS.mem_toFinset.mp hy⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

end PaperLib.NumberTheory.ShimuraVariety.HermitianGenusMass.ProductDiscAsymptotics
