module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.SeriesIntegrality
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus

/-!
# Riemann–Roch Spaces and Genus of a Smoothed Elliptic Chain

For the function field `chainField e g` of the `A_{e-1}`-smoothed chain of `g ≥ 1` copies of an
elliptic function field `E / K` over `L = LaurentSeries K`, we prove that the formal section
subspaces `chainSectionSubspace e g m` coincide with the Riemann–Roch spaces `L(m • poles xF)`,
and deduce the exact pole degree and genus formula:

* `AlgebraicGeometry.riemannRochSpace_nsmul_poles_eq_chainSectionSubspace`:
  `riemannRochSpace (m • Divisor.poles hF xF) = chainSectionSubspace e g m` for all `m : ℕ`.
* `AlgebraicGeometry.degree_poles_and_genus_chainField`:
  `Divisor.degree (Divisor.poles hF xF) = ellipticPoleDegree K * g` and
  `genus (LaurentSeries K) (chainField e g) = g`.
* `AlgebraicGeometry.genus_chainField`:
  `genus (LaurentSeries K) (chainField e g) = g`.
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry IntermediateField

namespace AlgebraicGeometry

universe u

section ChainRiemannRochAndGenus

variable {K E : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
variable (hE : IsFunctionField K E) (O : Place K E) {p q : Place K E} {up uq : E}
variable (hup : p.ord up = 1) (huq : q.ord uq = 1)

/-- The constant section `1` belongs to `chainSectionSpace e g 0`. -/
theorem one_mem_chainSectionSpace {e : ℕ} (he : 1 ≤ e) (g : ℕ) :
    (1 : Fin g → PowerSeries E) ∈ chainSectionSpace hE O hup huq he g 0 := by
  refine ⟨fun i n P hne ↦ ?_, fun i _ ↦ ?_⟩
  · change PowerSeries.coeff n (1 : PowerSeries E) ≠ 0 at hne
    rw [PowerSeries.coeff_one] at hne
    have hn0 : n = 0 := by by_contra h; simp [h] at hne
    subst hn0
    change (P = O → -((ellipticPoleDegree K * 0 : ℕ) : ℤ) ≤
        P.ord (PowerSeries.coeff 0 (1 : PowerSeries E))) ∧
      (P ≠ O → (i.1 = 0 ∨ P ≠ p) → (i.1 + 1 = g ∨ P ≠ q) →
        0 ≤ P.ord (PowerSeries.coeff 0 (1 : PowerSeries E)))
    simp [PowerSeries.coeff_one]
  · exact ⟨1, by rw [map_one]; exact (map_one _).symm, by rw [map_one]; exact (map_one _).symm⟩

/-- The pole divisor of the lifted degree-`1` base function in `chainField e g`. -/
noncomputable def chainPolesDivisor (hgE : genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {e : ℕ} (he : 1 ≤ e) {g : ℕ} [NeZero g]
    {fE : E}
    (hfE_mem : fE ∈ riemannRochSpace
      (((ellipticPoleDegree K : ℕ) : ℤ) • WeilDivisor.ofPoint O))
    (hfE_ord : O.ord fE = -(ellipticPoleDegree K : ℤ))
    (hfE_p : 1 ≤ p.ord fE) (hfE_q : 1 ≤ q.ord fE)
    {xChain : Fin g → PowerSeries E}
    (hx_mem : xChain ∈ chainSectionSpace hE O hup huq he g 1)
    (hx_const : ∀ i : Fin g, PowerSeries.constantCoeff (xChain i) = fE) :
    Divisor (LaurentSeries K) (chainField hE O hup huq he g) :=
  let hFF := isFunctionField_chainField hE O hup huq hgE hOp hOq hpq he
    hfE_mem hfE_ord hfE_p hfE_q hx_mem hx_const
  Divisor.poles hFF.2.2
    (Units.mk0 (algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
      (chainRingToAlg hE O hup huq he g ⟨xChain, ⟨1, hx_mem⟩⟩)) hFF.1.ne_zero)

@[simp]
theorem chainPolesDivisor_def (hgE : genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {e : ℕ} (he : 1 ≤ e) {g : ℕ} [NeZero g]
    {fE : E}
    (hfE_mem : fE ∈ riemannRochSpace
      (((ellipticPoleDegree K : ℕ) : ℤ) • WeilDivisor.ofPoint O))
    (hfE_ord : O.ord fE = -(ellipticPoleDegree K : ℤ))
    (hfE_p : 1 ≤ p.ord fE) (hfE_q : 1 ≤ q.ord fE)
    {xChain : Fin g → PowerSeries E}
    (hx_mem : xChain ∈ chainSectionSpace hE O hup huq he g 1)
    (hx_const : ∀ i : Fin g, PowerSeries.constantCoeff (xChain i) = fE) :
    chainPolesDivisor hE O hup huq hgE hOp hOq hpq he
        hfE_mem hfE_ord hfE_p hfE_q hx_mem hx_const =
      let hFF := isFunctionField_chainField hE O hup huq hgE hOp hOq hpq he
        hfE_mem hfE_ord hfE_p hfE_q hx_mem hx_const
      Divisor.poles hFF.2.2
        (Units.mk0 (algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
          (chainRingToAlg hE O hup huq he g ⟨xChain, ⟨1, hx_mem⟩⟩)) hFF.1.ne_zero) :=
  rfl

/-- Every element of `chainSectionSubspace e g m` lies in `riemannRochSpace (m • poles xF)`. -/
theorem chainSectionSubspace_le_riemannRochSpace (hgE : genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {e : ℕ} (he : 1 ≤ e) {g : ℕ} [NeZero g]
    {fE : E}
    (hfE_mem : fE ∈ riemannRochSpace
      (((ellipticPoleDegree K : ℕ) : ℤ) • WeilDivisor.ofPoint O))
    (hfE_ord : O.ord fE = -(ellipticPoleDegree K : ℤ))
    (hfE_p : 1 ≤ p.ord fE) (hfE_q : 1 ≤ q.ord fE)
    {xChain : Fin g → PowerSeries E}
    (hx_mem : xChain ∈ chainSectionSpace hE O hup huq he g 1)
    (hx_const : ∀ i : Fin g, PowerSeries.constantCoeff (xChain i) = fE)
    (m : ℕ) :
    chainSectionSubspace hE O hup huq he (g := g) m ≤
      riemannRochSpace (m • chainPolesDivisor hE O hup huq hgE hOp hOq hpq he
        hfE_mem hfE_ord hfE_p hfE_q hx_mem hx_const) := by
  classical
  dsimp only [chainPolesDivisor]
  have hg : 1 ≤ g := Nat.pos_of_ne_zero (NeZero.ne g)
  let xF : chainField hE O hup huq he g :=
    algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
      (chainRingToAlg hE O hup huq he g ⟨xChain, ⟨1, hx_mem⟩⟩)
  have hFF := isFunctionField_chainField hE O hup huq hgE hOp hOq hpq he
    hfE_mem hfE_ord hfE_p hfE_q hx_mem hx_const
  let hF : IsFunctionField (LaurentSeries K) (chainField hE O hup huq he g) := hFF.2.2
  have hx_ne : xF ≠ 0 := hFF.1.ne_zero
  let L := LaurentSeries K
  let F := chainField hE O hup huq he g
  let Lx : Subalgebra L F := Algebra.adjoin L ({xF} : Set F)
  let Lxinv : Subalgebra L F := Algebra.adjoin L ({xF⁻¹} : Set F)
  let V : ℕ → Submodule L F := fun r ↦ chainSectionSubspace hE O hup huq he (g := g) r
  have hV_fin : ∀ r : ℕ, 1 ≤ r → FiniteDimensional L (V r) := fun r hr ↦ by
    have hfr := finrank_chainSectionSubspace hE O hup huq hgE hOp hOq hpq he (g := g) hr
    have hpos : 0 < Module.finrank L (V r) := by
      rw [hfr]
      have hd0 : 4 ≤ ellipticPoleDegree K := four_le_ellipticPoleDegree K
      have hmul1 : 4 ≤ ellipticPoleDegree K * r :=
        hd0.trans (Nat.le_mul_of_pos_right _ (by omega))
      have hmul2 : 4 * g ≤ ellipticPoleDegree K * r * g := Nat.mul_le_mul_right g hmul1
      omega
    exact Module.finite_of_finrank_pos hpos
  have hV_mono : ∀ {r₁ r₂ : ℕ}, r₁ ≤ r₂ → V r₁ ≤ V r₂ := fun hr z hz ↦
    Submodule.span_induction
      (fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸
        Submodule.subset_span ⟨s, chainSectionSpace_mono hE O hup huq he hr hs, rfl⟩)
      (Submodule.zero_mem _)
      (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun c _ _ ha ↦ Submodule.smul_mem _ c ha)
      hz
  have hV_mul : ∀ {r₁ r₂ : ℕ} {a b : F}, a ∈ V r₁ → b ∈ V r₂ → a * b ∈ V (r₁ + r₂) := by
    intro r₁ r₂ a b ha hb
    refine Submodule.span_induction (p := fun u _ ↦ u * b ∈ V (r₁ + r₂)) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨s₁, hs₁, rfl⟩
      refine Submodule.span_induction (p := fun v _ ↦
          algebraMap (chainAlg hE O hup huq he g) F
            (chainRingToAlg hE O hup huq he g ⟨s₁, ⟨r₁, hs₁⟩⟩) * v ∈ V (r₁ + r₂)) ?_ ?_ ?_ ?_ hb
      · rintro _ ⟨s₂, hs₂, rfl⟩
        have heq : algebraMap (chainAlg hE O hup huq he g) F
              (chainRingToAlg hE O hup huq he g ⟨s₁, ⟨r₁, hs₁⟩⟩) *
            algebraMap (chainAlg hE O hup huq he g) F
              (chainRingToAlg hE O hup huq he g ⟨s₂, ⟨r₂, hs₂⟩⟩) =
            algebraMap (chainAlg hE O hup huq he g) F
              (chainRingToAlg hE O hup huq he g
                ⟨s₁ * s₂, ⟨r₁ + r₂, mul_mem_chainSectionSpace hE O hup huq he hs₁ hs₂⟩⟩) := by
          rw [← map_mul, ← map_mul]; rfl
        rw [heq]
        exact Submodule.subset_span
          ⟨s₁ * s₂, mul_mem_chainSectionSpace hE O hup huq he hs₁ hs₂, rfl⟩
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro u v _ _ hu hv; rw [mul_add]; exact Submodule.add_mem _ hu hv
      · intro c u _ hu; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hu
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
    · intro c u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hu
  have hfg_span : ∀ (A : Subalgebra L F) (W : Submodule L F), FiniteDimensional L W →
      (Submodule.span A (W : Set F)).FG := by
    intro A W hW
    obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := L) (M := W)
    refine ⟨T.image Subtype.val, ?_⟩
    apply le_antisymm
    · rw [Submodule.span_le]
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨w, _, rfl⟩
      exact Submodule.subset_span w.2
    · rw [Submodule.span_le]
      intro v hv
      have hvT : (⟨v, hv⟩ : W) ∈ Submodule.span L (T : Set W) := by rw [hT]; trivial
      exact Submodule.span_induction (x := (⟨v, hv⟩ : W))
        (p := fun (w : W) _ ↦ (w : F) ∈ Submodule.span A (T.image Subtype.val : Set F))
        (fun w hw ↦ Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hw)))
        (Submodule.zero_mem _)
        (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
        (fun c w _ hw ↦ by
          rw [SetLike.val_smul, ← algebraMap_smul A c (w : F)]
          exact Submodule.smul_mem _ _ hw)
        hvT
  -- Part 1: `M_pos := span_{Lx} (V 2)` is FG over `Lx`, nontrivial, and contains every `V r`.
  let M_pos : Submodule Lx F := Submodule.span Lx (V 2 : Set F)
  have hM_pos_fg : M_pos.FG := hfg_span Lx (V 2) (hV_fin 2 (by omega))
  have h1_V2 : (1 : F) ∈ V 2 := by
    have h1s : (1 : Fin g → PowerSeries E) ∈ chainSectionSpace hE O hup huq he g 2 :=
      chainSectionSpace_mono hE O hup huq he (by omega : 0 ≤ 2)
        (one_mem_chainSectionSpace hE O hup huq he g)
    have h1r : (⟨1, ⟨2, h1s⟩⟩ : chainRing hE O hup huq he g) = 1 := rfl
    have heq : (1 : F) = algebraMap (chainAlg hE O hup huq he g) F
        (chainRingToAlg hE O hup huq he g ⟨1, ⟨2, h1s⟩⟩) := by
      rw [h1r, map_one, map_one]
    rw [heq]
    exact Submodule.subset_span ⟨1, h1s, rfl⟩
  have hM_pos_ne : M_pos ≠ ⊥ := by
    intro h0
    have h1m : (1 : F) ∈ M_pos := Submodule.subset_span h1_V2
    rw [h0] at h1m
    simp at h1m
  have hV_le_M_pos : ∀ r : ℕ, ∀ z ∈ V r, z ∈ M_pos := by
    intro r
    induction r with
    | zero =>
      intro z hz
      exact Submodule.subset_span (hV_mono (by omega : 0 ≤ 2) hz)
    | succ r ih =>
      intro z hz
      by_cases hr2 : r + 1 ≤ 2
      · exact Submodule.subset_span (hV_mono hr2 hz)
      · have hr3 : 3 ≤ r + 1 := by omega
        refine Submodule.span_induction (p := fun u _ ↦ u ∈ M_pos) ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨s, hs, rfl⟩
          obtain ⟨qS, hqS, rS, hrS, hdecomp⟩ := chainSectionSpace_decomp hE O hup huq hgE
            hOp hOq hpq hfE_mem hfE_ord hfE_p hfE_q he hr3 hx_mem hx_const hs
          have hq_mem : algebraMap (chainAlg hE O hup huq he g) F
              (chainRingToAlg hE O hup huq he g ⟨qS, ⟨r, by simpa using hqS⟩⟩) ∈ M_pos :=
            ih _ (Submodule.subset_span ⟨qS, by simpa using hqS, rfl⟩)
          have hr_mem : algebraMap (chainAlg hE O hup huq he g) F
              (chainRingToAlg hE O hup huq he g ⟨rS, ⟨2, hrS⟩⟩) ∈ M_pos :=
            Submodule.subset_span (Submodule.subset_span ⟨rS, hrS, rfl⟩)
          have heqF : algebraMap (chainAlg hE O hup huq he g) F
              (chainRingToAlg hE O hup huq he g ⟨s, ⟨r + 1, hs⟩⟩) =
              (⟨xF, Algebra.subset_adjoin rfl⟩ : Lx) •
                algebraMap (chainAlg hE O hup huq he g) F
                  (chainRingToAlg hE O hup huq he g ⟨qS, ⟨r, by simpa using hqS⟩⟩) +
              algebraMap (chainAlg hE O hup huq he g) F
                (chainRingToAlg hE O hup huq he g ⟨rS, ⟨2, hrS⟩⟩) := by
            apply chainEval_injective hE O hup huq he ⟨0, hg⟩
            simp only [map_add, Subalgebra.smul_def, smul_eq_mul, map_mul, F, xF,
              chainEval_algebraMap, chainRingToAlg_val_apply]
            have h0 : s ⟨0, hg⟩ = xChain ⟨0, hg⟩ * qS ⟨0, hg⟩ + rS ⟨0, hg⟩ :=
              congrFun hdecomp ⟨0, hg⟩
            rw [h0, map_add, map_mul]
          rw [heqF]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ hq_mem) hr_mem
        · exact Submodule.zero_mem _
        · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
        · intro c a _ ha
          rw [← algebraMap_smul Lx c a]
          exact Submodule.smul_mem _ _ ha
  -- Part 2: `M_neg := span_{Lxinv} (V 0 ⊔ xF⁻¹ • V 1 ⊔ xF⁻² • V 2)` is FG over `Lxinv`,
  -- nontrivial, and contains `xF⁻ʳ • V r` for all `r : ℕ`.
  let W_neg : Submodule L F :=
    V 0 ⊔ (V 1).map (LinearMap.mulLeft L xF⁻¹) ⊔ (V 2).map (LinearMap.mulLeft L (xF⁻¹ ^ 2))
  have hW_neg_fin : FiniteDimensional L W_neg := by
    let _ : FiniteDimensional L (V 1) := hV_fin 1 le_rfl
    let _ : FiniteDimensional L (V 2) := hV_fin 2 (by omega)
    let _ : FiniteDimensional L (V 0) :=
      Submodule.finiteDimensional_of_le (hV_mono (by omega : 0 ≤ 1))
    let _ : FiniteDimensional L ((V 1).map (LinearMap.mulLeft L xF⁻¹)) := inferInstance
    let _ : FiniteDimensional L ((V 2).map (LinearMap.mulLeft L (xF⁻¹ ^ 2))) := inferInstance
    infer_instance
  let M_neg : Submodule Lxinv F := Submodule.span Lxinv (W_neg : Set F)
  have hM_neg_fg : M_neg.FG := hfg_span Lxinv W_neg hW_neg_fin
  have h1_W_neg : (1 : F) ∈ W_neg := by
    have h1_V0 : (1 : F) ∈ V 0 := by
      have h1s := one_mem_chainSectionSpace hE O hup huq he g
      have h1r : (⟨1, ⟨0, h1s⟩⟩ : chainRing hE O hup huq he g) = 1 := rfl
      have heq : (1 : F) = algebraMap (chainAlg hE O hup huq he g) F
          (chainRingToAlg hE O hup huq he g ⟨1, ⟨0, h1s⟩⟩) := by
        rw [h1r, map_one, map_one]
      rw [heq]; exact Submodule.subset_span ⟨1, h1s, rfl⟩
    exact Submodule.mem_sup_left (Submodule.mem_sup_left h1_V0)
  have hM_neg_ne : M_neg ≠ ⊥ := by
    intro h0
    have h1m : (1 : F) ∈ M_neg := Submodule.subset_span h1_W_neg
    rw [h0] at h1m
    simp at h1m
  have hV_le_M_neg : ∀ r : ℕ, ∀ z ∈ V r, z * (xF⁻¹) ^ r ∈ M_neg := by
    intro r
    induction r with
    | zero =>
      intro z hz
      rw [pow_zero, mul_one]
      exact Submodule.subset_span (Submodule.mem_sup_left (Submodule.mem_sup_left hz))
    | succ r ih =>
      intro z hz
      rcases r with _ | _ | r
      · rw [pow_one, mul_comm]
        exact Submodule.subset_span
          (Submodule.mem_sup_left (Submodule.mem_sup_right ⟨z, hz, rfl⟩))
      · rw [mul_comm]
        exact Submodule.subset_span (Submodule.mem_sup_right ⟨z, hz, rfl⟩)
      · have hr3 : 3 ≤ r + 3 := by omega
        refine Submodule.span_induction
          (p := fun u _ ↦ u * (xF⁻¹) ^ (r + 3) ∈ M_neg) ?_ ?_ ?_ ?_ hz
        · rintro _ ⟨s, hs, rfl⟩
          obtain ⟨qS, hqS, rS, hrS, hdecomp⟩ := chainSectionSpace_decomp hE O hup huq hgE
            hOp hOq hpq hfE_mem hfE_ord hfE_p hfE_q he hr3 hx_mem hx_const hs
          have hq_mem : algebraMap (chainAlg hE O hup huq he g) F
              (chainRingToAlg hE O hup huq he g ⟨qS, ⟨r + 2, by simpa using hqS⟩⟩) *
              (xF⁻¹) ^ (r + 2) ∈ M_neg :=
            ih _ (Submodule.subset_span ⟨qS, by simpa using hqS, rfl⟩)
          have hr_mem : algebraMap (chainAlg hE O hup huq he g) F
              (chainRingToAlg hE O hup huq he g ⟨rS, ⟨2, hrS⟩⟩) * (xF⁻¹) ^ 2 ∈ M_neg := by
            rw [mul_comm]
            exact Submodule.subset_span (Submodule.mem_sup_right
              ⟨_, Submodule.subset_span ⟨rS, hrS, rfl⟩, rfl⟩)
          have hs_eq : algebraMap (chainAlg hE O hup huq he g) F
              (chainRingToAlg hE O hup huq he g ⟨s, ⟨r + 3, hs⟩⟩) =
              xF * algebraMap (chainAlg hE O hup huq he g) F
                (chainRingToAlg hE O hup huq he g ⟨qS, ⟨r + 2, by simpa using hqS⟩⟩) +
              algebraMap (chainAlg hE O hup huq he g) F
                (chainRingToAlg hE O hup huq he g ⟨rS, ⟨2, hrS⟩⟩) := by
            apply chainEval_injective hE O hup huq he ⟨0, hg⟩
            simp only [map_add, map_mul, F, xF, chainEval_algebraMap, chainRingToAlg_val_apply]
            have h0 : s ⟨0, hg⟩ = xChain ⟨0, hg⟩ * qS ⟨0, hg⟩ + rS ⟨0, hg⟩ :=
              congrFun hdecomp ⟨0, hg⟩
            rw [h0, map_add, map_mul]
          have hterm1 : (xF * algebraMap (chainAlg hE O hup huq he g) F
              (chainRingToAlg hE O hup huq he g ⟨qS, ⟨r + 2, by simpa using hqS⟩⟩)) *
              (xF⁻¹) ^ (r + 3) =
              algebraMap (chainAlg hE O hup huq he g) F
                (chainRingToAlg hE O hup huq he g ⟨qS, ⟨r + 2, by simpa using hqS⟩⟩) *
                (xF⁻¹) ^ (r + 2) := by
            rw [pow_succ]
            have hinv : xF⁻¹ * (xF * algebraMap (chainAlg hE O hup huq he g) F
                (chainRingToAlg hE O hup huq he g ⟨qS, ⟨r + 2, by simpa using hqS⟩⟩)) =
                algebraMap (chainAlg hE O hup huq he g) F
                  (chainRingToAlg hE O hup huq he g ⟨qS, ⟨r + 2, by simpa using hqS⟩⟩) := by
              rw [← mul_assoc, inv_mul_cancel₀ hx_ne, one_mul]
            calc (xF * algebraMap (chainAlg hE O hup huq he g) F
                    (chainRingToAlg hE O hup huq he g ⟨qS, ⟨r + 2, by simpa using hqS⟩⟩)) *
                  ((xF⁻¹) ^ (r + 2) * xF⁻¹)
                = xF⁻¹ * (xF * algebraMap (chainAlg hE O hup huq he g) F
                    (chainRingToAlg hE O hup huq he g ⟨qS, ⟨r + 2, by simpa using hqS⟩⟩)) *
                    (xF⁻¹) ^ (r + 2) := by ring
              _ = _ := by rw [hinv]
          have hterm2 : algebraMap (chainAlg hE O hup huq he g) F
              (chainRingToAlg hE O hup huq he g ⟨rS, ⟨2, hrS⟩⟩) * (xF⁻¹) ^ (r + 3) =
              ((⟨xF⁻¹, Algebra.subset_adjoin rfl⟩ : Lxinv) ^ (r + 1)) •
                (algebraMap (chainAlg hE O hup huq he g) F
                  (chainRingToAlg hE O hup huq he g ⟨rS, ⟨2, hrS⟩⟩) * (xF⁻¹) ^ 2) := by
            simp only [Subalgebra.smul_def, smul_eq_mul, SubmonoidClass.coe_pow]
            have hpow : (xF⁻¹) ^ (r + 3) = (xF⁻¹) ^ (r + 1) * (xF⁻¹) ^ 2 := by rw [← pow_add]
            rw [hpow]; ring
          rw [hs_eq, add_mul, hterm1, hterm2]
          exact Submodule.add_mem _ hq_mem (Submodule.smul_mem _ _ hr_mem)
        · rw [zero_mul]; exact Submodule.zero_mem _
        · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
        · intro c a _ ha
          rw [smul_mul_assoc, ← algebraMap_smul Lxinv c _]
          exact Submodule.smul_mem _ _ ha
  intro z hz
  rw [mem_riemannRochSpace_nsmul_poles_iff_isIntegral hF hx_ne m z]
  refine ⟨?_, ?_⟩
  · refine isIntegral_of_smul_mem_submodule M_pos hM_pos_ne hM_pos_fg z fun n hn ↦ ?_
    refine Submodule.span_induction (p := fun u _ ↦ z * u ∈ M_pos) ?_ ?_ ?_ ?_ hn
    · intro u hu
      exact hV_le_M_pos (m + 2) (z * u) (hV_mul hz hu)
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha
  · refine isIntegral_of_smul_mem_submodule M_neg hM_neg_ne hM_neg_fg (z * (xF⁻¹) ^ m)
      fun n hn ↦ ?_
    refine Submodule.span_induction (p := fun u _ ↦ (z * (xF⁻¹) ^ m) * u ∈ M_neg) ?_ ?_ ?_ ?_ hn
    · intro u hu
      rcases Submodule.mem_sup.mp hu with ⟨u01, hu01, u2, hu2, rfl⟩
      rw [mul_add]
      refine Submodule.add_mem _ ?_ ?_
      · rcases Submodule.mem_sup.mp hu01 with ⟨u0, hu0, u1, hu1, rfl⟩
        rw [mul_add]
        refine Submodule.add_mem _ ?_ ?_
        · have heq : z * (xF⁻¹) ^ m * u0 = (z * u0) * (xF⁻¹) ^ (m + 0) := by rw [add_zero]; ring
          rw [heq]
          exact hV_le_M_neg (m + 0) (z * u0) (hV_mul hz hu0)
        · rcases hu1 with ⟨v1, hv1, rfl⟩
          change z * (xF⁻¹) ^ m * (xF⁻¹ * v1) ∈ M_neg
          have heq : z * (xF⁻¹) ^ m * (xF⁻¹ * v1) = (z * v1) * (xF⁻¹) ^ (m + 1) := by
            rw [pow_succ]; ring
          rw [heq]
          exact hV_le_M_neg (m + 1) (z * v1) (hV_mul hz hv1)
      · rcases hu2 with ⟨v2, hv2, rfl⟩
        change z * (xF⁻¹) ^ m * ((xF⁻¹) ^ 2 * v2) ∈ M_neg
        have heq : z * (xF⁻¹) ^ m * ((xF⁻¹) ^ 2 * v2) = (z * v2) * (xF⁻¹) ^ (m + 2) := by
          rw [pow_add]; ring
        rw [heq]
        exact hV_le_M_neg (m + 2) (z * v2) (hV_mul hz hv2)
    · rw [mul_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha

/-- `PowerSeries.map f` is injective whenever `f` is injective. -/
private theorem injective_powerSeries_map {R S : Type u} [Semiring R] [Semiring S]
    (f : R →+* S) (hf : Function.Injective f) : Function.Injective (PowerSeries.map f) := by
  intro a b hab
  refine PowerSeries.ext fun n ↦ hf ?_
  have h1 := congrArg (PowerSeries.coeff n) hab
  rwa [PowerSeries.coeff_map, PowerSeries.coeff_map] at h1

omit [IsAlgClosed K] in
/-- Abstract lifting of a subring `R ⊆ F` generated by `PowerSeries K` and one element `y` into
`PowerSeries A` for any subring-like embedding `j : A →+* E` containing `K`. -/
private theorem exists_hom_to_powerSeries_subring {F A : Type u} [Field F] [CommRing A]
    [Algebra (LaurentSeries K) F]
    (j : A →+* E) (hj : Function.Injective j)
    (algKA : K →+* A) (halg : j.comp algKA = algebraMap K E)
    (ev : F →+* LaurentSeries E)
    (hev_ps : ∀ p : PowerSeries K,
      ev (algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K p)) =
        HahnSeries.ofPowerSeries ℤ E (PowerSeries.map (algebraMap K E) p))
    {y : F} {yPS : PowerSeries A}
    (hy : HahnSeries.ofPowerSeries ℤ E (PowerSeries.map j yPS) = ev y) :
    let R : Subring F := Subring.closure
      (Set.range (fun p : PowerSeries K ↦
          algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K p)) ∪ {y})
    ∃ φ : R →+* PowerSeries A, ∀ r : R,
      HahnSeries.ofPowerSeries ℤ E (PowerSeries.map j (φ r)) = ev r.1 := by
  dsimp only
  let R : Subring F := Subring.closure
    (Set.range (fun p : PowerSeries K ↦
        algebraMap (LaurentSeries K) F (HahnSeries.ofPowerSeries ℤ K p)) ∪ {y})
  let ι : PowerSeries A →+* LaurentSeries E :=
    (HahnSeries.ofPowerSeries ℤ E).comp (PowerSeries.map j)
  have hinj : Function.Injective ι := fun a b hab ↦
    injective_powerSeries_map j hj (HahnSeries.ofPowerSeries_injective (Γ := ℤ) hab)
  have hmem : ∀ r ∈ R, ev r ∈ ι.range := by
    intro r hr
    have hle : R ≤ ι.range.comap ev := by
      rw [Subring.closure_le]
      rintro u (⟨p, rfl⟩ | rfl)
      · refine ⟨PowerSeries.map algKA p, ?_⟩
        change HahnSeries.ofPowerSeries ℤ E (PowerSeries.map j (PowerSeries.map algKA p)) = _
        rw [hev_ps p]
        exact congrArg (HahnSeries.ofPowerSeries ℤ E) (PowerSeries.ext fun t ↦ by
          rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
          exact RingHom.congr_fun halg (PowerSeries.coeff t p))
      · exact ⟨yPS, hy⟩
    exact hle hr
  let e : PowerSeries A ≃+* ι.range :=
    RingEquiv.ofBijective ι.rangeRestrict
      ⟨fun a b hab ↦ hinj (congrArg Subtype.val hab), ι.rangeRestrict_surjective⟩
  let φ : R →+* PowerSeries A :=
    e.symm.toRingHom.comp ((ev.comp R.subtype).codRestrict ι.range fun r ↦ hmem r.1 r.2)
  refine ⟨φ, fun r ↦ ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply
    (((ev.comp R.subtype).codRestrict ι.range fun u ↦ hmem u.1 u.2) r))

omit [IsAlgClosed K] in
/-- Abstract transfer of integrality over a subring `R ⊆ F` to a monic polynomial over
`PowerSeries A` annihilating `w : PowerSeries E`. -/
private theorem exists_monic_annihilating_powerSeries_subring {F A : Type u} [Field F] [CommRing A]
    {R : Subring F} {ev : F →+* LaurentSeries E} {j : A →+* E}
    (φ : R →+* PowerSeries A)
    (hφ : ∀ r : R, HahnSeries.ofPowerSeries ℤ E (PowerSeries.map j (φ r)) = ev r.1)
    {z : F} {w : PowerSeries E} (hw : HahnSeries.ofPowerSeries ℤ E w = ev z)
    (hz : IsIntegral R z) :
    ∃ Q : Polynomial (PowerSeries A),
      Q.Monic ∧ Polynomial.eval₂ (PowerSeries.map j) w Q = 0 := by
  obtain ⟨P, hPmon, hPeval⟩ := hz
  refine ⟨P.map φ, hPmon.map φ, ?_⟩
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  rw [map_zero, Polynomial.hom_eval₂, Polynomial.eval₂_map, hw]
  have hcomp : ((HahnSeries.ofPowerSeries ℤ E).comp (PowerSeries.map j)).comp φ =
      ev.comp R.subtype :=
    RingHom.ext fun r ↦ hφ r
  rw [hcomp]
  have hmap := congrArg ev hPeval
  rw [map_zero, Polynomial.hom_eval₂] at hmap
  exact hmap

/-- Helper for `riemannRochSpace_le_chainSectionSubspace`: pole bound at `O` on component `i`. -/
private theorem chain_pole_at_O {e : ℕ} (he : 1 ≤ e) {g : ℕ} [NeZero g]
    {fE : E} (hfE_ord : O.ord fE = -(ellipticPoleDegree K : ℤ))
    {xChain : Fin g → PowerSeries E}
    (hx_mem : xChain ∈ chainSectionSpace hE O hup huq he g 1)
    (hx_const : ∀ i : Fin g, PowerSeries.constantCoeff (xChain i) = fE)
    {M0 m : ℕ} {sa' sb' : Fin g → PowerSeries E}
    (hsa'M : sa' ∈ chainSectionSpace hE O hup huq he g M0)
    (hsb'M : sb' ∈ chainSectionSpace hE O hup huq he g M0)
    (hsb'_ne : ∀ i : Fin g, sb' i ≠ 0)
    {z' : chainField hE O hup huq he g}
    {s : Fin g → PowerSeries E}
    (hs_eval : ∀ i : Fin g, HahnSeries.ofPowerSeries ℤ E (s i) = chainEval hE O hup huq he i z')
    (hsb_mul_s : ∀ i : Fin g, sb' i * s i = sa' i)
    (hx_ne : (algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
      (chainRingToAlg hE O hup huq he g ⟨xChain, ⟨1, hx_mem⟩⟩)) ≠ 0)
    (hz'_neg : IsIntegral (Subring.closure
      (Set.range (fun p : PowerSeries K ↦
          algebraMap (LaurentSeries K) (chainField hE O hup huq he g)
            (HahnSeries.ofPowerSeries ℤ K p)) ∪
        {(algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
          (chainRingToAlg hE O hup huq he g ⟨xChain, ⟨1, hx_mem⟩⟩))⁻¹}))
      (z' * ((algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
        (chainRingToAlg hE O hup huq he g ⟨xChain, ⟨1, hx_mem⟩⟩))⁻¹) ^ m))
    (i : Fin g) (n : ℕ) (hsn0 : PowerSeries.coeff n (s i) ≠ 0) :
    -((ellipticPoleDegree K * m : ℕ) : ℤ) ≤ O.ord (PowerSeries.coeff n (s i)) := by
  let F := chainField hE O hup huq he g
  let xF : F := algebraMap (chainAlg hE O hup huq he g) F
    (chainRingToAlg hE O hup huq he g ⟨xChain, ⟨1, hx_mem⟩⟩)
  have hfE_ne : fE ≠ 0 := by
    intro h; rw [h, Place.ord_zero] at hfE_ord
    have := four_le_ellipticPoleDegree K; omega
  obtain ⟨uO, _, huO⟩ := O.exists_ne_zero_ord_eq 1
  obtain ⟨invX, hinvX⟩ : ∃ invX : PowerSeries O.integers,
      xChain i * PowerSeries.map O.integers.subtype invX = 1 := by
    let uO_ps : PowerSeries O.integers := PowerSeries.mk fun r ↦
      ⟨fE⁻¹ * PowerSeries.coeff r (xChain i), by
        rw [O.mem_integers_iff_ord_nonneg]
        by_cases hc : PowerSeries.coeff r (xChain i) = 0
        · simp [hc]
        · rw [O.ord_mul (inv_ne_zero hfE_ne) hc, O.ord_inv, hfE_ord]
          have hO := (hx_mem.1 i r O hc).1 rfl
          rw [mul_one] at hO; omega⟩
    have huO_const : PowerSeries.constantCoeff uO_ps = 1 := by
      apply Subtype.ext
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_mk]
      simp [PowerSeries.coeff_zero_eq_constantCoeff, hx_const i, inv_mul_cancel₀ hfE_ne]
    have huO_unit : IsUnit uO_ps :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (huO_const ▸ isUnit_one)
    let fEinvO : O.integers := ⟨fE⁻¹, by
      rw [O.mem_integers_iff_ord_nonneg, O.ord_inv, hfE_ord]
      have := four_le_ellipticPoleDegree K; omega⟩
    refine ⟨PowerSeries.C fEinvO * (IsUnit.unit huO_unit)⁻¹.val, ?_⟩
    have hmap_uO : PowerSeries.map O.integers.subtype uO_ps = PowerSeries.C fE⁻¹ * xChain i := by
      ext r; simp [uO_ps, PowerSeries.coeff_C_mul]
    have hmul1 : PowerSeries.map O.integers.subtype uO_ps *
        PowerSeries.map O.integers.subtype (IsUnit.unit huO_unit)⁻¹.val = 1 := by
      rw [← map_mul, IsUnit.mul_val_inv, map_one]
    simp only [map_mul, PowerSeries.map_C]
    change xChain i * (PowerSeries.C fE⁻¹ * PowerSeries.map O.integers.subtype _) = 1
    rw [← mul_assoc, mul_comm (xChain i), ← hmap_uO, hmul1]
  have hinv_eq : HahnSeries.ofPowerSeries ℤ E (PowerSeries.map O.integers.subtype invX) =
      chainEval hE O hup huq he i xF⁻¹ := by
    have hxneE : chainEval hE O hup huq he i xF ≠ 0 :=
      fun h0 ↦ hx_ne (chainEval_injective hE O hup huq he i (by rwa [map_zero]))
    apply mul_left_cancel₀ hxneE
    rw [← map_mul, mul_inv_cancel₀ hx_ne, map_one, chainEval_algebraMap,
      chainRingToAlg_val_apply, ← map_mul, hinvX, map_one]
  let algKO : K →+* O.integers :=
    { toFun := fun c ↦
        ⟨algebraMap K E c, by rw [O.mem_integers_iff_ord_nonneg, O.ord_algebraMap]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ a b) }
  obtain ⟨φO, hφO_spec⟩ :=
    exists_hom_to_powerSeries_subring O.integers.subtype Subtype.val_injective
      algKO rfl (chainEval hE O hup huq he i)
      (fun p ↦ by rw [chainEval_scalar, laurentMap_ofPowerSeries]) hinv_eq
  let wO : PowerSeries E := s i * PowerSeries.map O.integers.subtype (invX ^ m)
  have hwO_eval : HahnSeries.ofPowerSeries ℤ E wO =
      chainEval hE O hup huq he i (z' * (xF⁻¹) ^ m) := by
    simp only [wO, map_mul, map_pow, hs_eval i, hinv_eq]
  obtain ⟨Q, hQmon, hQ_wO⟩ :=
    exists_monic_annihilating_powerSeries_subring φO hφO_spec hwO_eval hz'_neg
  obtain ⟨aO, haO_map⟩ : ∃ aO : PowerSeries O.integers,
      PowerSeries.map O.integers.subtype aO = PowerSeries.C ((fE⁻¹) ^ M0) * sa' i := by
    refine ⟨PowerSeries.mk fun r ↦ ⟨(fE⁻¹) ^ M0 * PowerSeries.coeff r (sa' i), ?_⟩, ?_⟩
    · rw [O.mem_integers_iff_ord_nonneg]
      by_cases hc : PowerSeries.coeff r (sa' i) = 0
      · simp [hc]
      · rw [O.ord_mul (pow_ne_zero M0 (inv_ne_zero hfE_ne)) hc,
          O.ord_pow fE⁻¹ M0, O.ord_inv, hfE_ord]
        have hordO := (hsa'M.1 i r O hc).1 rfl
        have : ((ellipticPoleDegree K * M0 : ℕ) : ℤ) =
            (M0 : ℤ) * (ellipticPoleDegree K : ℤ) := by push_cast; ring
        linarith
    · ext r; simp [PowerSeries.coeff_C_mul]
  obtain ⟨bO, hbO_map, hbO_ne⟩ : ∃ bO : PowerSeries O.integers,
      PowerSeries.map O.integers.subtype bO = PowerSeries.C ((fE⁻¹) ^ M0) * sb' i ∧ bO ≠ 0 := by
    let b0 : PowerSeries O.integers := PowerSeries.mk fun r ↦
      ⟨(fE⁻¹) ^ M0 * PowerSeries.coeff r (sb' i), by
        rw [O.mem_integers_iff_ord_nonneg]
        by_cases hc : PowerSeries.coeff r (sb' i) = 0
        · simp [hc]
        · rw [O.ord_mul (pow_ne_zero M0 (inv_ne_zero hfE_ne)) hc,
            O.ord_pow fE⁻¹ M0, O.ord_inv, hfE_ord]
          have hordO := (hsb'M.1 i r O hc).1 rfl
          have : ((ellipticPoleDegree K * M0 : ℕ) : ℤ) =
              (M0 : ℤ) * (ellipticPoleDegree K : ℤ) := by push_cast; ring
          linarith⟩
    refine ⟨b0, by ext r; simp [b0, PowerSeries.coeff_C_mul], fun h0 ↦ hsb'_ne i ?_⟩
    ext r
    have hr := congrArg (fun t : PowerSeries O.integers ↦ (PowerSeries.coeff r t).1) h0
    simp only [b0, PowerSeries.coeff_mk, map_zero, ZeroMemClass.coe_zero] at hr
    exact (mul_eq_zero.mp hr).resolve_left (pow_ne_zero M0 (inv_ne_zero hfE_ne))
  have hbO_mul : PowerSeries.map O.integers.subtype bO * wO =
      PowerSeries.map O.integers.subtype (aO * invX ^ m) := by
    rw [map_mul, hbO_map, haO_map]
    simp only [wO]
    rw [mul_assoc, ← mul_assoc (sb' i), hsb_mul_s i, mul_assoc]
  have hwO_int : ∀ r : ℕ, PowerSeries.coeff r wO ∈ O.integers :=
    coeff_mem_integers_of_isIntegral_powerSeries hE O huO hbO_ne hbO_mul hQmon hQ_wO
  have hs_eq_wO : s i = wO * (xChain i) ^ m := by
    simp only [wO, map_pow, mul_assoc, ← mul_pow, mul_comm (PowerSeries.map _ invX), hinvX,
      one_pow, mul_one]
  have hxpow_mem : ∀ r : ℕ, (fun j : Fin g ↦ xChain j ^ r) ∈
      chainSectionSpace hE O hup huq he g r := fun r ↦ by
    induction r with
    | zero => exact one_mem_chainSectionSpace hE O hup huq he g
    | succ r ih =>
      exact mul_mem_chainSectionSpace hE O hup huq he ih hx_mem
  have hmul_O : (fE⁻¹) ^ m * PowerSeries.coeff n (s i) ∈ O.integers := by
    rw [hs_eq_wO, PowerSeries.coeff_mul, Finset.mul_sum]
    refine O.integers.toSubring.sum_mem fun jj _ ↦ ?_
    have heq : (fE⁻¹) ^ m * (PowerSeries.coeff jj.1 wO *
        PowerSeries.coeff jj.2 (xChain i ^ m)) =
        PowerSeries.coeff jj.1 wO * ((fE⁻¹) ^ m * PowerSeries.coeff jj.2 (xChain i ^ m)) := by
      ring
    rw [heq]
    refine O.integers.toSubring.mul_mem (hwO_int jj.1) ?_
    change (fE⁻¹) ^ m * PowerSeries.coeff jj.2 (xChain i ^ m) ∈ O.integers
    rw [O.mem_integers_iff_ord_nonneg]
    by_cases h2 : PowerSeries.coeff jj.2 (xChain i ^ m) = 0
    · simp [h2]
    · have hord := ((hxpow_mem m).1 i jj.2 O h2).1 rfl
      rw [O.ord_mul (pow_ne_zero m (inv_ne_zero hfE_ne)) h2,
        O.ord_pow fE⁻¹ m, O.ord_inv, hfE_ord]
      have : ((ellipticPoleDegree K * m : ℕ) : ℤ) =
          (m : ℤ) * (ellipticPoleDegree K : ℤ) := by push_cast; ring
      linarith
  have hord_mul : 0 ≤ O.ord ((fE⁻¹) ^ m * PowerSeries.coeff n (s i)) :=
    O.mem_integers_iff_ord_nonneg.mp hmul_O
  rw [O.ord_mul (pow_ne_zero m (inv_ne_zero hfE_ne)) hsn0,
    O.ord_pow fE⁻¹ m, O.ord_inv, hfE_ord] at hord_mul
  have : ((ellipticPoleDegree K * m : ℕ) : ℤ) =
      (m : ℤ) * (ellipticPoleDegree K : ℤ) := by push_cast; ring
  linarith

/-- Helper for `riemannRochSpace_le_chainSectionSubspace`: regularity away from `O` and nodes. -/
private theorem chain_reg_away_from_O {e : ℕ} (he : 1 ≤ e) {g : ℕ} [NeZero g]
    {xChain : Fin g → PowerSeries E}
    (hx_mem : xChain ∈ chainSectionSpace hE O hup huq he g 1)
    {M0 : ℕ} {sa' sb' : Fin g → PowerSeries E}
    (hsa'M : sa' ∈ chainSectionSpace hE O hup huq he g M0)
    (hsb'M : sb' ∈ chainSectionSpace hE O hup huq he g M0)
    (hsb'_ne : ∀ i : Fin g, sb' i ≠ 0)
    {z' : chainField hE O hup huq he g}
    {s : Fin g → PowerSeries E}
    (hs_eval : ∀ i : Fin g, HahnSeries.ofPowerSeries ℤ E (s i) = chainEval hE O hup huq he i z')
    (hsb_mul_s : ∀ i : Fin g, sb' i * s i = sa' i)
    (hz'_pos : IsIntegral (Subring.closure
      (Set.range (fun p : PowerSeries K ↦
          algebraMap (LaurentSeries K) (chainField hE O hup huq he g)
            (HahnSeries.ofPowerSeries ℤ K p)) ∪
        {algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
          (chainRingToAlg hE O hup huq he g ⟨xChain, ⟨1, hx_mem⟩⟩)})) z')
    (i : Fin g) (n : ℕ) (v : Place K E)
    (hvO : v ≠ O) (hvp : i.1 = 0 ∨ v ≠ p) (hvq : i.1 + 1 = g ∨ v ≠ q) :
    0 ≤ v.ord (PowerSeries.coeff n (s i)) := by
  obtain ⟨uv, _, huv⟩ := v.exists_ne_zero_ord_eq 1
  obtain ⟨xPS, hxPS⟩ : ∃ xPS : PowerSeries v.integers,
      HahnSeries.ofPowerSeries ℤ E (PowerSeries.map v.integers.subtype xPS) =
        chainEval hE O hup huq he i
          (algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
            (chainRingToAlg hE O hup huq he g ⟨xChain, ⟨1, hx_mem⟩⟩)) := by
    refine ⟨PowerSeries.mk fun r ↦ ⟨PowerSeries.coeff r (xChain i), ?_⟩, ?_⟩
    · rw [v.mem_integers_iff_ord_nonneg]
      by_cases h0 : PowerSeries.coeff r (xChain i) = 0
      · simp [h0]
      · exact (hx_mem.1 i r v h0).2 hvO hvp hvq
    · rw [chainEval_algebraMap, chainRingToAlg_val_apply]
      exact congrArg (HahnSeries.ofPowerSeries ℤ E) (PowerSeries.ext fun r ↦ by simp)
  let algKv : K →+* v.integers :=
    { toFun := fun c ↦
        ⟨algebraMap K E c, by rw [v.mem_integers_iff_ord_nonneg, v.ord_algebraMap]⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b ↦ Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b ↦ Subtype.ext (map_add _ a b) }
  obtain ⟨φv, hφv_spec⟩ :=
    exists_hom_to_powerSeries_subring v.integers.subtype Subtype.val_injective
      algKv rfl (chainEval hE O hup huq he i)
      (fun p ↦ by rw [chainEval_scalar, laurentMap_ofPowerSeries]) hxPS
  obtain ⟨P, hPmon, hP_s⟩ :=
    exists_monic_annihilating_powerSeries_subring φv hφv_spec (hs_eval i) hz'_pos
  obtain ⟨av, hav_map⟩ : ∃ av : PowerSeries v.integers,
      PowerSeries.map v.integers.subtype av = sa' i := by
    refine ⟨PowerSeries.mk fun r ↦ ⟨PowerSeries.coeff r (sa' i), ?_⟩, by ext r; simp⟩
    rw [v.mem_integers_iff_ord_nonneg]
    by_cases h0 : PowerSeries.coeff r (sa' i) = 0
    · simp [h0]
    · exact (hsa'M.1 i r v h0).2 hvO hvp hvq
  obtain ⟨bv, hbv_map, hbv_ne⟩ : ∃ bv : PowerSeries v.integers,
      PowerSeries.map v.integers.subtype bv = sb' i ∧ bv ≠ 0 := by
    let b0 : PowerSeries v.integers := PowerSeries.mk fun r ↦
      ⟨PowerSeries.coeff r (sb' i), by
        rw [v.mem_integers_iff_ord_nonneg]
        by_cases h0 : PowerSeries.coeff r (sb' i) = 0
        · simp [h0]
        · exact (hsb'M.1 i r v h0).2 hvO hvp hvq⟩
    refine ⟨b0, by ext r; simp [b0], fun h0 ↦ hsb'_ne i ?_⟩
    ext r
    have hr := congrArg (fun t : PowerSeries v.integers ↦ (PowerSeries.coeff r t).1) h0
    simpa [b0] using hr
  have hbv_mul : PowerSeries.map v.integers.subtype bv * s i =
      PowerSeries.map v.integers.subtype av := by
    rw [hbv_map, hav_map, hsb_mul_s i]
  exact v.mem_integers_iff_ord_nonneg.mp
    (coeff_mem_integers_of_isIntegral_powerSeries hE v huv hbv_ne hbv_mul hPmon hP_s n)

/-- Helper for `riemannRochSpace_le_chainSectionSubspace`: node gluing across bridge `i`. -/
private theorem chain_node_glue {e : ℕ} (he : 1 ≤ e) {g : ℕ} [NeZero g]
    {xChain : Fin g → PowerSeries E}
    (hx_mem : xChain ∈ chainSectionSpace hE O hup huq he g 1)
    {M0 : ℕ} {sa' sb' : Fin g → PowerSeries E}
    (hsa'M : sa' ∈ chainSectionSpace hE O hup huq he g M0)
    (hsb'M : sb' ∈ chainSectionSpace hE O hup huq he g M0)
    (hsb'_ne : ∀ i : Fin g, sb' i ≠ 0)
    {z' : chainField hE O hup huq he g}
    {s : Fin g → PowerSeries E}
    (hs_eval : ∀ i : Fin g, HahnSeries.ofPowerSeries ℤ E (s i) = chainEval hE O hup huq he i z')
    (hsb_mul_s : ∀ i : Fin g, sb' i * s i = sa' i)
    (hz'_pos : IsIntegral (Subring.closure
      (Set.range (fun p : PowerSeries K ↦
          algebraMap (LaurentSeries K) (chainField hE O hup huq he g)
            (HahnSeries.ofPowerSeries ℤ K p)) ∪
        {algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
          (chainRingToAlg hE O hup huq he g ⟨xChain, ⟨1, hx_mem⟩⟩)})) z')
    (i : ℕ) (hi : i + 1 < g) :
    ∃ h : nodeSubring K e,
      nodeToLeft K he h = PowerSeries.map (placeLaurentHom hE q huq).toRingHom
        (s ⟨i, by omega⟩) ∧
      nodeToRight K he h = PowerSeries.map (placeLaurentHom hE p hup).toRingHom
        (s ⟨i + 1, hi⟩) := by
  have hg : 1 ≤ g := Nat.pos_of_ne_zero (NeZero.ne g)
  let L := LaurentSeries K
  let F := chainField hE O hup huq he g
  let xF : F := algebraMap (chainAlg hE O hup huq he g) F
    (chainRingToAlg hE O hup huq he g ⟨xChain, ⟨1, hx_mem⟩⟩)
  let Rpos : Subring F := Subring.closure
    (Set.range (fun p : PowerSeries K ↦
        algebraMap L F (HahnSeries.ofPowerSeries ℤ K p)) ∪ {xF})
  obtain ⟨ha_node, haL, haR⟩ := hsa'M.2 i hi
  obtain ⟨hb_node, hbL, hbR⟩ := hsb'M.2 i hi
  have hb_node_ne : hb_node ≠ 0 := by
    intro h0
    have hL0 : PowerSeries.map (placeLaurentHom hE q huq).toRingHom (sb' ⟨i, by omega⟩) = 0 := by
      rw [← hbL, h0, map_zero]
    apply hsb'_ne ⟨i, by omega⟩
    ext r
    apply injective_placeLaurentHom hE q huq
    have h1 := congrArg (PowerSeries.coeff r) hL0
    rw [PowerSeries.coeff_map, map_zero] at h1
    exact h1.trans (map_zero _).symm
  have hRpos_in_ring : ∀ r ∈ Rpos, ∃ t : chainRing hE O hup huq he g,
      algebraMap (chainAlg hE O hup huq he g) F (chainRingToAlg hE O hup huq he g t) = r := by
    intro r hr
    refine Subring.closure_induction (p := fun u _ ↦ ∃ t : chainRing hE O hup huq he g,
        algebraMap (chainAlg hE O hup huq he g) F (chainRingToAlg hE O hup huq he g t) = u)
      ?_ ?_ ?_ ?_ ?_ ?_ hr
    · rintro u (⟨p, rfl⟩ | rfl)
      · refine ⟨algebraMap (PowerSeries K) (chainRing hE O hup huq he g) p, ?_⟩
        apply chainEval_injective hE O hup huq he ⟨0, hg⟩
        rw [chainEval_algebraMap, chainRingToAlg_val_apply, chainEval_scalar,
          laurentMap_ofPowerSeries]
        rfl
      · exact ⟨⟨xChain, ⟨1, hx_mem⟩⟩, rfl⟩
    · exact ⟨0, by rw [RingHom.map_zero, map_zero]⟩
    · exact ⟨1, by rw [RingHom.map_one, map_one]⟩
    · rintro _ _ _ _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
      exact ⟨t₁ + t₂, by rw [RingHom.map_add, RingHom.map_add, ht₁, ht₂]⟩
    · rintro _ _ ⟨t, ht⟩
      exact ⟨-t, by rw [RingHom.map_neg, RingHom.map_neg, ht]⟩
    · rintro _ _ _ _ ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩
      exact ⟨t₁ * t₂, by rw [RingHom.map_mul, RingHom.map_mul, ht₁, ht₂]⟩
  have hRpos_node : ∀ r : Rpos, ∃ h : nodeSubring K e,
      ∃ t : PowerSeries E,
        HahnSeries.ofPowerSeries ℤ E t = chainEval hE O hup huq he ⟨i, by omega⟩ r.1 ∧
        nodeToLeft K he h = PowerSeries.map (placeLaurentHom hE q huq).toRingHom t := by
    intro r
    obtain ⟨tR, htR⟩ := hRpos_in_ring r.1 r.2
    obtain ⟨mt, hmt⟩ := tR.2
    obtain ⟨h, hL, _⟩ := hmt.2 i hi
    refine ⟨h, tR.1 ⟨i, by omega⟩, ?_, hL⟩
    rw [← htR, chainEval_algebraMap, chainRingToAlg_val_apply]
  let φ_i : Rpos →+* PowerSeries E :=
    { toFun := fun r ↦ Classical.choose (Classical.choose_spec (hRpos_node r))
      map_one' := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
        rw [(Classical.choose_spec (Classical.choose_spec (hRpos_node 1))).1, map_one]
        exact map_one _)
      map_mul' := fun a b ↦ HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
        rw [map_mul, (Classical.choose_spec (Classical.choose_spec (hRpos_node (a * b)))).1,
          (Classical.choose_spec (Classical.choose_spec (hRpos_node a))).1,
          (Classical.choose_spec (Classical.choose_spec (hRpos_node b))).1]
        exact map_mul _ a.1 b.1)
      map_zero' := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
        rw [(Classical.choose_spec (Classical.choose_spec (hRpos_node 0))).1, map_zero]
        exact map_zero _)
      map_add' := fun a b ↦ HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
        rw [map_add, (Classical.choose_spec (Classical.choose_spec (hRpos_node (a + b)))).1,
          (Classical.choose_spec (Classical.choose_spec (hRpos_node a))).1,
          (Classical.choose_spec (Classical.choose_spec (hRpos_node b))).1]
        exact map_add _ a.1 b.1) }
  let ψ_node : Rpos →+* nodeSubring K e :=
    { toFun := fun r ↦ Classical.choose (hRpos_node r)
      map_one' := injective_nodeToLeft K he (by
        rw [(Classical.choose_spec (Classical.choose_spec (hRpos_node 1))).2, map_one]
        change PowerSeries.map (placeLaurentHom hE q huq).toRingHom (φ_i 1) = 1
        rw [map_one, map_one])
      map_mul' := fun a b ↦ injective_nodeToLeft K he (by
        rw [map_mul, (Classical.choose_spec (Classical.choose_spec (hRpos_node (a * b)))).2,
          (Classical.choose_spec (Classical.choose_spec (hRpos_node a))).2,
          (Classical.choose_spec (Classical.choose_spec (hRpos_node b))).2, ← map_mul]
        exact congrArg _ (map_mul φ_i a b))
      map_zero' := injective_nodeToLeft K he (by
        rw [(Classical.choose_spec (Classical.choose_spec (hRpos_node 0))).2, map_zero]
        change PowerSeries.map (placeLaurentHom hE q huq).toRingHom (φ_i 0) = 0
        rw [map_zero, map_zero])
      map_add' := fun a b ↦ injective_nodeToLeft K he (by
        rw [map_add, (Classical.choose_spec (Classical.choose_spec (hRpos_node (a + b)))).2,
          (Classical.choose_spec (Classical.choose_spec (hRpos_node a))).2,
          (Classical.choose_spec (Classical.choose_spec (hRpos_node b))).2, ← map_add]
        exact congrArg _ (map_add φ_i a b)) }
  obtain ⟨P, hPmon, hPeval⟩ := hz'_pos
  have hP_i : Polynomial.eval₂ φ_i (s ⟨i, by omega⟩) P = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_zero, Polynomial.hom_eval₂, hs_eval ⟨i, by omega⟩]
    have hcomp : (HahnSeries.ofPowerSeries ℤ E).comp φ_i =
        (chainEval hE O hup huq he ⟨i, by omega⟩).comp Rpos.subtype :=
      RingHom.ext fun r ↦ (Classical.choose_spec (Classical.choose_spec (hRpos_node r))).1
    rw [hcomp]
    have hmap := congrArg (chainEval hE O hup huq he ⟨i, by omega⟩) hPeval
    rw [map_zero, Polynomial.hom_eval₂] at hmap
    exact hmap
  have hP_node : Polynomial.eval₂ (nodeToLeft K he)
      (PowerSeries.map (placeLaurentHom hE q huq).toRingHom (s ⟨i, by omega⟩))
      (P.map ψ_node) = 0 := by
    rw [Polynomial.eval₂_map]
    have hcomp : (nodeToLeft K he).comp ψ_node =
        (PowerSeries.map (placeLaurentHom hE q huq).toRingHom).comp φ_i :=
      RingHom.ext fun r ↦ (Classical.choose_spec (Classical.choose_spec (hRpos_node r))).2
    rw [hcomp, ← Polynomial.hom_eval₂, hP_i, map_zero]
  have hLmul : nodeToLeft K he hb_node *
      PowerSeries.map (placeLaurentHom hE q huq).toRingHom (s ⟨i, by omega⟩) =
      nodeToLeft K he ha_node := by
    rw [hbL, haL, ← map_mul, hsb_mul_s ⟨i, by omega⟩]
  have hRmul : nodeToRight K he hb_node *
      PowerSeries.map (placeLaurentHom hE p hup).toRingHom (s ⟨i + 1, hi⟩) =
      nodeToRight K he ha_node := by
    rw [hbR, haR, ← map_mul, hsb_mul_s ⟨i + 1, hi⟩]
  exact node_glue_of_isIntegral he hb_node_ne hLmul hRmul (hPmon.map ψ_node) hP_node

/-- Every element of `riemannRochSpace (m • poles xF)` lies in `chainSectionSubspace e g m`. -/
theorem riemannRochSpace_le_chainSectionSubspace (hgE : genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {e : ℕ} (he : 1 ≤ e) {g : ℕ} [NeZero g]
    {fE : E}
    (hfE_mem : fE ∈ riemannRochSpace
      (((ellipticPoleDegree K : ℕ) : ℤ) • WeilDivisor.ofPoint O))
    (hfE_ord : O.ord fE = -(ellipticPoleDegree K : ℤ))
    (hfE_p : 1 ≤ p.ord fE) (hfE_q : 1 ≤ q.ord fE)
    {xChain : Fin g → PowerSeries E}
    (hx_mem : xChain ∈ chainSectionSpace hE O hup huq he g 1)
    (hx_const : ∀ i : Fin g, PowerSeries.constantCoeff (xChain i) = fE)
    (m : ℕ) :
    riemannRochSpace (m • chainPolesDivisor hE O hup huq hgE hOp hOq hpq he
      hfE_mem hfE_ord hfE_p hfE_q hx_mem hx_const) ≤
      chainSectionSubspace hE O hup huq he (g := g) m := by
  dsimp only [chainPolesDivisor]
  have hg : 1 ≤ g := Nat.pos_of_ne_zero (NeZero.ne g)
  let xF : chainField hE O hup huq he g :=
    algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
      (chainRingToAlg hE O hup huq he g ⟨xChain, ⟨1, hx_mem⟩⟩)
  have hFF := isFunctionField_chainField hE O hup huq hgE hOp hOq hpq he
    hfE_mem hfE_ord hfE_p hfE_q hx_mem hx_const
  let hF : IsFunctionField (LaurentSeries K) (chainField hE O hup huq he g) := hFF.2.2
  have hx_ne : xF ≠ 0 := hFF.1.ne_zero
  let L := LaurentSeries K
  let F := chainField hE O hup huq he g
  intro z hz
  rw [mem_riemannRochSpace_nsmul_poles_iff_isIntegral hF hx_ne m z] at hz
  obtain ⟨k₁, hk₁⟩ := exists_pow_pi_mul_isIntegral_of_isIntegral_adjoin hz.1
  obtain ⟨k₂, hk₂⟩ := exists_pow_pi_mul_isIntegral_of_isIntegral_adjoin hz.2
  let k : ℕ := max k₁ k₂
  let Rpos : Subring F := Subring.closure
    (Set.range (fun p : PowerSeries K ↦
        algebraMap L F (HahnSeries.ofPowerSeries ℤ K p)) ∪ {xF})
  let Rneg : Subring F := Subring.closure
    (Set.range (fun p : PowerSeries K ↦
        algebraMap L F (HahnSeries.ofPowerSeries ℤ K p)) ∪ {xF⁻¹})
  have hpi_mem : ∀ (R : Subring F) (hR : Set.range (fun p : PowerSeries K ↦
        algebraMap L F (HahnSeries.ofPowerSeries ℤ K p)) ⊆ R) (d : ℕ),
      algebraMap L F (HahnSeries.single (d : ℤ) 1) ∈ R := fun R hR d ↦ by
    have heq : HahnSeries.single (d : ℤ) (1 : K) =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ d) := by
      ext t
      by_cases ht : 0 ≤ t
      · obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le ht
        rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_X_pow, HahnSeries.coeff_single]
        simp [Nat.cast_inj, eq_comm]
      · push Not at ht
        rw [ofPowerSeries_coeff_of_neg _ ht, HahnSeries.coeff_single_of_ne (by omega)]
    rw [heq]
    exact hR ⟨PowerSeries.X ^ d, rfl⟩
  let z' : F := algebraMap L F (HahnSeries.single (k : ℤ) 1) * z
  have hz'_pos : IsIntegral Rpos z' := by
    have hidx : ((k - k₁ : ℕ) : ℤ) + (k₁ : ℤ) = (k : ℤ) := by
      have : k₁ ≤ k := le_max_left k₁ k₂; omega
    have hsplit : z' = algebraMap L F (HahnSeries.single ((k - k₁ : ℕ) : ℤ) 1) *
        (algebraMap L F (HahnSeries.single (k₁ : ℤ) 1) * z) := by
      rw [← mul_assoc, ← map_mul, HahnSeries.single_mul_single, one_mul, hidx]
    rw [hsplit]
    have hmem1 : algebraMap L F (HahnSeries.single ((k - k₁ : ℕ) : ℤ) 1) ∈ Rpos :=
      hpi_mem Rpos (Set.subset_union_left.trans Subring.subset_closure) (k - k₁)
    exact IsIntegral.mul (isIntegral_algebraMap (x := (⟨_, hmem1⟩ : Rpos))) hk₁
  have hz'_neg : IsIntegral Rneg (z' * (xF⁻¹) ^ m) := by
    have hidx : ((k - k₂ : ℕ) : ℤ) + (k₂ : ℤ) = (k : ℤ) := by
      have : k₂ ≤ k := le_max_right k₁ k₂; omega
    have hsplit : z' * (xF⁻¹) ^ m =
        algebraMap L F (HahnSeries.single ((k - k₂ : ℕ) : ℤ) 1) *
        (algebraMap L F (HahnSeries.single (k₂ : ℤ) 1) * (z * (xF⁻¹) ^ m)) := by
      rw [← mul_assoc, ← mul_assoc, ← map_mul, HahnSeries.single_mul_single, one_mul, hidx]
    rw [hsplit]
    have hmem2 : algebraMap L F (HahnSeries.single ((k - k₂ : ℕ) : ℤ) 1) ∈ Rneg :=
      hpi_mem Rneg (Set.subset_union_left.trans Subring.subset_closure) (k - k₂)
    exact IsIntegral.mul (isIntegral_algebraMap (x := (⟨_, hmem2⟩ : Rneg))) hk₂
  obtain ⟨aAlg, bAlg, hbAlg, hz'div⟩ :=
    IsFractionRing.div_surjective (A := chainAlg hE O hup huq he g) z'
  obtain ⟨ka, sa, hsa, ha_eq⟩ := aAlg.2
  obtain ⟨kb, sb, hsb, hb_eq⟩ := bAlg.2
  let K0 : ℕ := max ka kb
  let sa' : Fin g → PowerSeries E := (PowerSeries.X : PowerSeries K) ^ (K0 - ka) • sa
  let sb' : Fin g → PowerSeries E := (PowerSeries.X : PowerSeries K) ^ (K0 - kb) • sb
  have hsa' : sa' ∈ chainRing hE O hup huq he g := Subalgebra.smul_mem _ hsa _
  have hsb' : sb' ∈ chainRing hE O hup huq he g := Subalgebra.smul_mem _ hsb _
  obtain ⟨Ma, hMa⟩ := hsa'
  obtain ⟨Mb, hMb⟩ := hsb'
  let M0 : ℕ := max Ma Mb
  have hsa'M : sa' ∈ chainSectionSpace hE O hup huq he g M0 :=
    chainSectionSpace_mono hE O hup huq he (le_max_left Ma Mb) hMa
  have hsb'M : sb' ∈ chainSectionSpace hE O hup huq he g M0 :=
    chainSectionSpace_mono hE O hup huq he (le_max_right Ma Mb) hMb
  have hsmul_apply : ∀ (r : ℕ) (t : Fin g → PowerSeries E) (i : Fin g),
      ((PowerSeries.X : PowerSeries K) ^ r • t) i = PowerSeries.X ^ r * t i := by
    intro r t i
    change PowerSeries.map (algebraMap K E) ((PowerSeries.X : PowerSeries K) ^ r) * t i = _
    rw [map_pow, PowerSeries.map_X]
  have hsb'_ne : ∀ i : Fin g, sb' i ≠ 0 := fun i h0 ↦ by
    dsimp only [sb'] at h0
    rw [hsmul_apply] at h0
    have hb_ne0 : bAlg ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hbAlg
    have hsb_i0 : sb i = 0 :=
      (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ PowerSeries.X_ne_zero)
    have hb_comp0 : bAlg.1 i = 0 := by rw [hb_eq i, hsb_i0, map_zero, mul_zero]
    exact hb_ne0 (Subtype.ext
      (chainAlg_eq_zero_of_component_eq_zero hE O hup huq he bAlg.2 hb_comp0))
  have hbz'_eval : ∀ i : Fin g,
      HahnSeries.ofPowerSeries ℤ E (sb' i) * chainEval hE O hup huq he i z' =
        HahnSeries.ofPowerSeries ℤ E (sa' i) := by
    intro i
    have h1 : algebraMap (chainAlg hE O hup huq he g) F bAlg * z' =
        algebraMap (chainAlg hE O hup huq he g) F aAlg := by
      rw [← hz'div]
      have hb_neF : algebraMap (chainAlg hE O hup huq he g) F bAlg ≠ 0 := fun h0 ↦
        (mem_nonZeroDivisors_iff_ne_zero.mp hbAlg)
          (IsFractionRing.injective (chainAlg hE O hup huq he g) F (by rwa [map_zero]))
      exact mul_div_cancel₀ _ hb_neF
    have h2 := congrArg (chainEval hE O hup huq he i) h1
    rw [map_mul, chainEval_algebraMap, chainEval_algebraMap, ha_eq i, hb_eq i] at h2
    have hX : ∀ (r : ℕ), HahnSeries.ofPowerSeries ℤ E (PowerSeries.X ^ r : PowerSeries E) =
        HahnSeries.single (r : ℤ) 1 := fun r ↦ by
      ext t
      by_cases ht : 0 ≤ t
      · obtain ⟨u, rfl⟩ := Int.eq_ofNat_of_zero_le ht
        rw [HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_X_pow, HahnSeries.coeff_single]
        simp [Nat.cast_inj, eq_comm]
      · push Not at ht
        rw [ofPowerSeries_coeff_of_neg _ ht, HahnSeries.coeff_single_of_ne (by omega)]
    have hmulK0 := congrArg (fun u ↦ HahnSeries.single (K0 : ℤ) (1 : E) * u) h2
    have hidxb : (K0 : ℤ) + -(kb : ℤ) = ((K0 - kb : ℕ) : ℤ) := by
      have : kb ≤ K0 := le_max_right ka kb; omega
    have hidxa : (K0 : ℤ) + -(ka : ℤ) = ((K0 - ka : ℕ) : ℤ) := by
      have : ka ≤ K0 := le_max_left ka kb; omega
    have hleft : HahnSeries.single (K0 : ℤ) (1 : E) *
        (HahnSeries.single (-(kb : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ E (sb i) *
          chainEval hE O hup huq he i z') =
        HahnSeries.ofPowerSeries ℤ E (sb' i) * chainEval hE O hup huq he i z' := by
      dsimp only [sb']
      rw [hsmul_apply, map_mul (HahnSeries.ofPowerSeries ℤ E), hX]
      rw [← mul_assoc, ← mul_assoc, HahnSeries.single_mul_single, one_mul, hidxb]
    have hright : HahnSeries.single (K0 : ℤ) (1 : E) *
        (HahnSeries.single (-(ka : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ E (sa i)) =
        HahnSeries.ofPowerSeries ℤ E (sa' i) := by
      dsimp only [sa']
      rw [hsmul_apply, map_mul (HahnSeries.ofPowerSeries ℤ E), hX]
      rw [← mul_assoc, HahnSeries.single_mul_single, one_mul, hidxa]
    rw [hleft, hright] at hmulK0
    exact hmulK0
  have hPS_exists : ∀ i : Fin g, ∃ s : PowerSeries E,
      HahnSeries.ofPowerSeries ℤ E s = chainEval hE O hup huq he i z' := by
    intro i
    have hmem_range : ∀ r ∈ Rpos, ∃ s : PowerSeries E,
        HahnSeries.ofPowerSeries ℤ E s = chainEval hE O hup huq he i r := by
      intro r hr
      refine Subring.closure_induction (p := fun u _ ↦ ∃ s : PowerSeries E,
          HahnSeries.ofPowerSeries ℤ E s = chainEval hE O hup huq he i u) ?_ ?_ ?_ ?_ ?_ ?_ hr
      · rintro u (⟨p, rfl⟩ | rfl)
        · exact ⟨PowerSeries.map (algebraMap K E) p, by
            rw [chainEval_scalar, laurentMap_ofPowerSeries]⟩
        · exact ⟨xChain i, by rw [chainEval_algebraMap, chainRingToAlg_val_apply]⟩
      · exact ⟨0, by rw [map_zero, map_zero]⟩
      · exact ⟨1, by rw [map_one, map_one]⟩
      · rintro _ _ _ _ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
        exact ⟨s₁ + s₂, by rw [map_add, map_add, hs₁, hs₂]⟩
      · rintro _ _ ⟨s, hs⟩
        exact ⟨-s, by rw [map_neg, map_neg, hs]⟩
      · rintro _ _ _ _ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
        exact ⟨s₁ * s₂, by rw [map_mul, map_mul, hs₁, hs₂]⟩
    let φ : Rpos →+* PowerSeries E :=
      { toFun := fun r ↦ Classical.choose (hmem_range r.1 r.2)
        map_one' := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
          rw [Classical.choose_spec (hmem_range (1 : Rpos).1 (1 : Rpos).2), map_one]
          exact map_one _)
        map_mul' := fun a b ↦ HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
          rw [map_mul, Classical.choose_spec (hmem_range (a * b).1 (a * b).2),
            Classical.choose_spec (hmem_range a.1 a.2),
            Classical.choose_spec (hmem_range b.1 b.2)]
          exact map_mul _ a.1 b.1)
        map_zero' := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
          rw [Classical.choose_spec (hmem_range (0 : Rpos).1 (0 : Rpos).2), map_zero]
          exact map_zero _)
        map_add' := fun a b ↦ HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by
          rw [map_add, Classical.choose_spec (hmem_range (a + b).1 (a + b).2),
            Classical.choose_spec (hmem_range a.1 a.2),
            Classical.choose_spec (hmem_range b.1 b.2)]
          exact map_add _ a.1 b.1) }
    obtain ⟨P, hPmon, hPeval⟩ := hz'_pos
    refine mem_range_ofPowerSeries_of_isIntegral (P := P.map φ) (hPmon.map φ) ?_
    have hmap := congrArg (chainEval hE O hup huq he i) hPeval
    rw [map_zero, Polynomial.hom_eval₂] at hmap
    rw [Polynomial.eval₂_map]
    have hcomp : (HahnSeries.ofPowerSeries ℤ E).comp φ =
        (chainEval hE O hup huq he i).comp Rpos.subtype :=
      RingHom.ext fun r ↦ Classical.choose_spec (hmem_range r.1 r.2)
    rw [hcomp]; exact hmap
  let s : Fin g → PowerSeries E := fun i ↦ Classical.choose (hPS_exists i)
  have hs_eval : ∀ i : Fin g, HahnSeries.ofPowerSeries ℤ E (s i) = chainEval hE O hup huq he i z' :=
    fun i ↦ Classical.choose_spec (hPS_exists i)
  have hsb_mul_s : ∀ i : Fin g, sb' i * s i = sa' i := fun i ↦
    HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by rw [map_mul, hs_eval i, hbz'_eval i])
  have hs_mem : s ∈ chainSectionSpace hE O hup huq he g m :=
    ⟨fun i n v hsn0 ↦
      ⟨fun hvO ↦ hvO ▸ chain_pole_at_O hE O hup huq he hfE_ord hx_mem hx_const hsa'M hsb'M hsb'_ne
          hs_eval hsb_mul_s hx_ne hz'_neg i n hsn0,
       fun hvO hvp hvq ↦ chain_reg_away_from_O hE O hup huq he hx_mem hsa'M hsb'M hsb'_ne
          hs_eval hsb_mul_s hz'_pos i n v hvO hvp hvq⟩,
     fun i hi ↦ chain_node_glue hE O hup huq he hx_mem hsa'M hsb'M hsb'_ne
        hs_eval hsb_mul_s hz'_pos i hi⟩
  have hz'_eq : z' = algebraMap (chainAlg hE O hup huq he g) F
      (chainRingToAlg hE O hup huq he g ⟨s, ⟨m, hs_mem⟩⟩) := by
    apply chainEval_injective hE O hup huq he ⟨0, hg⟩
    rw [chainEval_algebraMap, chainRingToAlg_val_apply, hs_eval ⟨0, hg⟩]
  have hz_eq : z = HahnSeries.single (-(k : ℤ)) (1 : K) •
      algebraMap (chainAlg hE O hup huq he g) F
        (chainRingToAlg hE O hup huq he g ⟨s, ⟨m, hs_mem⟩⟩) := by
    rw [← hz'_eq, Algebra.smul_def]
    simp only [z']
    rw [← mul_assoc, ← map_mul, HahnSeries.single_mul_single, one_mul, neg_add_cancel]
    have h1 : HahnSeries.single (0 : ℤ) (1 : K) = 1 := rfl
    rw [h1, map_one, one_mul]
  rw [hz_eq]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs_mem, rfl⟩)

/-- **Exact identification of Riemann–Roch spaces on `chainField e g`**:
`riemannRochSpace (m • poles xF) = chainSectionSubspace e g m` for every `m : ℕ`. -/
theorem riemannRochSpace_nsmul_poles_eq_chainSectionSubspace (hgE : genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {e : ℕ} (he : 1 ≤ e) {g : ℕ} [NeZero g]
    {fE : E}
    (hfE_mem : fE ∈ riemannRochSpace
      (((ellipticPoleDegree K : ℕ) : ℤ) • WeilDivisor.ofPoint O))
    (hfE_ord : O.ord fE = -(ellipticPoleDegree K : ℤ))
    (hfE_p : 1 ≤ p.ord fE) (hfE_q : 1 ≤ q.ord fE)
    {xChain : Fin g → PowerSeries E}
    (hx_mem : xChain ∈ chainSectionSpace hE O hup huq he g 1)
    (hx_const : ∀ i : Fin g, PowerSeries.constantCoeff (xChain i) = fE)
    (m : ℕ) :
    riemannRochSpace (m • chainPolesDivisor hE O hup huq hgE hOp hOq hpq he
      hfE_mem hfE_ord hfE_p hfE_q hx_mem hx_const) =
      chainSectionSubspace hE O hup huq he (g := g) m :=
  le_antisymm
    (riemannRochSpace_le_chainSectionSubspace hE O hup huq hgE hOp hOq hpq he
      hfE_mem hfE_ord hfE_p hfE_q hx_mem hx_const m)
    (chainSectionSubspace_le_riemannRochSpace hE O hup huq hgE hOp hOq hpq he
      hfE_mem hfE_ord hfE_p hfE_q hx_mem hx_const m)

/-- **Exact pole degree and genus formula for `chainField e g`**:
`Divisor.degree (chainPolesDivisor ...) = ellipticPoleDegree K * g` and
`genus (LaurentSeries K) (chainField e g) = g`. -/
theorem degree_poles_and_genus_chainField (hgE : genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {e : ℕ} (he : 1 ≤ e) {g : ℕ} [NeZero g]
    {fE : E}
    (hfE_mem : fE ∈ riemannRochSpace
      (((ellipticPoleDegree K : ℕ) : ℤ) • WeilDivisor.ofPoint O))
    (hfE_ord : O.ord fE = -(ellipticPoleDegree K : ℤ))
    (hfE_p : 1 ≤ p.ord fE) (hfE_q : 1 ≤ q.ord fE)
    {xChain : Fin g → PowerSeries E}
    (hx_mem : xChain ∈ chainSectionSpace hE O hup huq he g 1)
    (hx_const : ∀ i : Fin g, PowerSeries.constantCoeff (xChain i) = fE) :
    Divisor.degree (chainPolesDivisor hE O hup huq hgE hOp hOq hpq he
      hfE_mem hfE_ord hfE_p hfE_q hx_mem hx_const) =
        ((ellipticPoleDegree K * g : ℕ) : ℤ) ∧
      genus (LaurentSeries K) (chainField hE O hup huq he g) = g := by
  have hFF := isFunctionField_chainField hE O hup huq hgE hOp hOq hpq he
    hfE_mem hfE_ord hfE_p hfE_q hx_mem hx_const
  have hg : 1 ≤ g := Nat.pos_of_ne_zero (NeZero.ne g)
  let B := chainPolesDivisor hE O hup huq hgE hOp hOq hpq he
    hfE_mem hfE_ord hfE_p hfE_q hx_mem hx_const
  have hhex : IsIntegrallyClosedIn (LaurentSeries K) (chainField hE O hup huq he g) :=
    isIntegrallyClosedIn_chainField hE O hup huq he
  have hdegB_pos : 0 < Divisor.degree B := by
    let xF := algebraMap (chainAlg hE O hup huq he g) (chainField hE O hup huq he g)
      (chainRingToAlg hE O hup huq he g ⟨xChain, ⟨1, hx_mem⟩⟩)
    have hdeg_eq : Divisor.degree B =
        Module.finrank (LaurentSeries K)⟮xF⟯ (chainField hE O hup huq he g) :=
      Divisor.degree_poles hFF.2.2 (Units.mk0 xF hFF.1.ne_zero) hFF.1
    have _ : FiniteDimensional (LaurentSeries K)⟮xF⟯ (chainField hE O hup huq he g) := hFF.2.1
    rw [hdeg_eq]
    exact_mod_cast Module.finrank_pos
  obtain ⟨c, hc⟩ := exists_forall_dim_eq_degree_add_one_sub_genus hFF.2.2 hhex
  let m : ℕ := max 1 c.toNat
  have hm1 : 1 ≤ m := le_max_left 1 c.toNat
  have hdeg_m : c ≤ Divisor.degree (m • B) := by
    rw [map_nsmul, nsmul_eq_mul]
    have hm_c : c ≤ (m : ℤ) :=
      le_trans (Int.self_le_toNat c) (by exact_mod_cast le_max_right 1 c.toNat)
    nlinarith
  have hdeg_m1 : c ≤ Divisor.degree ((m + 1) • B) := by
    rw [map_nsmul, nsmul_eq_mul]
    have hm_c : c ≤ ((m + 1 : ℕ) : ℤ) :=
      le_trans (Int.self_le_toNat c)
        (by exact_mod_cast (le_max_right 1 c.toNat).trans (Nat.le_succ m))
    nlinarith
  have hrr_m := hc (m • B) hdeg_m
  have hrr_m1 := hc ((m + 1) • B) hdeg_m1
  have hdim_eq : ∀ k : ℕ, 1 ≤ k →
      ((k • B).dim : ℤ) = (ellipticPoleDegree K : ℤ) * (k : ℤ) * (g : ℤ) + 1 - (g : ℤ) := by
    intro k hk
    rw [Divisor.dim_def, riemannRochSpace_nsmul_poles_eq_chainSectionSubspace hE O hup huq hgE
      hOp hOq hpq he hfE_mem hfE_ord hfE_p hfE_q hx_mem hx_const k,
      finrank_chainSectionSubspace hE O hup huq hgE hOp hOq hpq he (g := g) hk]
    have hd0 : 4 ≤ ellipticPoleDegree K := four_le_ellipticPoleDegree K
    have hmul1 : 4 ≤ ellipticPoleDegree K * k :=
      hd0.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hmul2 : 4 * g ≤ ellipticPoleDegree K * k * g := Nat.mul_le_mul_right g hmul1
    have hge : g ≤ ellipticPoleDegree K * k * g + 1 := by omega
    rw [Int.ofNat_sub hge]
    push_cast
    ring
  rw [hdim_eq m hm1, map_nsmul, nsmul_eq_mul] at hrr_m
  rw [hdim_eq (m + 1) (by omega), map_nsmul, nsmul_eq_mul] at hrr_m1
  have hdegB : Divisor.degree B = ((ellipticPoleDegree K * g : ℕ) : ℤ) := by
    push_cast at hrr_m1 ⊢
    linarith
  have hgenus : genus (LaurentSeries K) (chainField hE O hup huq he g) = g := by
    rw [hdegB] at hrr_m
    push_cast at hrr_m
    have : (genus (LaurentSeries K) (chainField hE O hup huq he g) : ℤ) = (g : ℤ) := by linarith
    exact_mod_cast this
  exact ⟨hdegB, hgenus⟩

/-- **Genus of `chainField e g`**: for every `e ≥ 1` and `g ≥ 1`, the function field
`chainField e g` over `LaurentSeries K` has genus `g`. -/
theorem genus_chainField (hgE : genus K E = 1)
    (hOp : O ≠ p) (hOq : O ≠ q) (hpq : p ≠ q)
    {e : ℕ} (he : 1 ≤ e) {g : ℕ} [NeZero g] :
    genus (LaurentSeries K) (chainField hE O hup huq he g) = g := by
  obtain ⟨fE, hfE_mem, hfE_ord, hfE_p, hfE_q⟩ :=
    exists_elliptic_base_function hE hgE hOp hOq hpq
  have hfE_ne : fE ≠ 0 := by
    intro h; rw [h, Place.ord_zero] at hfE_ord
    have := four_le_ellipticPoleDegree K; omega
  have hfE_p1 : 1 ≤ p.ord fE := by omega
  have hfE_q1 : 1 ≤ q.ord fE := by omega
  have hspec : (fun _ : Fin g ↦ fE) ∈ chainSpecialSpace hE O hup huq g 1 := by
    refine ⟨fun _ ↦ by simpa using hfE_mem, fun i hi ↦ ?_⟩
    have hq0 :=
      coeff_placeLaurentHom_eq_zero_of_lt_ord hE q huq hfE_ne (by omega : (0 : ℤ) < q.ord fE)
    have hp0 :=
      coeff_placeLaurentHom_eq_zero_of_lt_ord hE p hup hfE_ne (by omega : (0 : ℤ) < p.ord fE)
    rw [hq0, hp0]
  obtain ⟨xChain, hx_mem, hx_const⟩ :=
    exists_chainSection_lift hE O hup huq hgE hOp hOq hpq he (by omega : 1 ≤ 1) hspec
  exact (degree_poles_and_genus_chainField hE O hup huq hgE hOp hOq hpq he
    hfE_mem hfE_ord hfE_p1 hfE_q1 hx_mem hx_const).2

end ChainRiemannRochAndGenus

end AlgebraicGeometry
