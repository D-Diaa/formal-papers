module

public import PaperLib.Analysis.PrimitiveEquations.PeriodicVelocity

/-!
# Modal $H^2$ Convection Bilinear Form and $\mu$-Independent Diagonal Estimate

Exact $H^2$ inner product decomposition, parity-preserving modal second derivatives `lapModeOdd`,
$H^3 \to H^1$ convection `convH1`/`convOddH1`, second-order modal Leibniz lift `convD1`/`convD2`,
exact Riesz identification `convFormH2_eq_inner_convH1`, and the $\mu$-independent Cao–Li–Titi
diagonal convection estimate `abs_convFormH2_self_le`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal RealInnerProductSpace


section ConvectionForm

/-- Exact $H^2$ inner product decomposition into $L^2$ inner products of order $0, 1, 2$ modal
derivatives. -/
theorem inner_H2_eq_sum_L2 (L₁ L₂ h : ℝ) (f g : PerH) :
    ⟪f, g⟫ =
      ⟪embedPerH L₁ L₂ h (Nat.zero_le 2) f, embedPerH L₁ L₂ h (Nat.zero_le 2) g⟫ +
      2 * ∑ a : Fin 3,
        ⟪embedPerH L₁ L₂ h (Nat.zero_le 1) (derivMode L₁ L₂ h a f),
          embedPerH L₁ L₂ h (Nat.zero_le 1) (derivMode L₁ L₂ h a g)⟫ +
      ∑ a : Fin 3, ∑ b : Fin 3,
        ⟪derivMode L₁ L₂ h b (derivMode L₁ L₂ h a f),
          derivMode L₁ L₂ h b (derivMode L₁ L₂ h a g)⟫ := by
  have h1 := inner_eq_embed_add_sum_derivMode L₁ L₂ h 1 f g
  have h0 := inner_eq_embed_add_sum_derivMode L₁ L₂ h 0
    (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) f) (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) g)
  have hd (a : Fin 3) := inner_eq_embed_add_sum_derivMode L₁ L₂ h 0
    (derivMode L₁ L₂ h a f) (derivMode L₁ L₂ h a g)
  simp_rw [embedPerH_comp, ← derivMode_comm_embedPerH L₁ L₂ h _ (Nat.zero_le 1)] at h0
  rw [h1, h0]
  simp_rw [hd, Finset.sum_add_distrib]
  ring

/-- One-step Sobolev embedding multiplier is independent of the Sobolev order $m$. -/
theorem embedFactor_succ (L₁ L₂ h : ℝ) (m : ℕ) (k : Fin 3 → ℤ) :
    embedFactor L₁ L₂ h m (m + 1) k = Real.sqrt (1 + freqSq L₁ L₂ h k)⁻¹ := by
  have hpos : 0 < 1 + freqSq L₁ L₂ h k := by linarith [freqSq_nonneg L₁ L₂ h k]
  simp only [embedFactor_def, sobolevWeight_def, pow_succ]
  congr 1
  rw [div_mul_eq_div_div, div_self (pow_pos hpos m).ne', one_div]

/-- Self-adjointness of `embedPerOdd` under the `PerOddH` inner product. -/
theorem inner_embedPerOdd_right (L₁ L₂ h : ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (u v : PerOddH) :
    ⟪u, embedPerOdd L₁ L₂ h hm v⟫ = ⟪embedPerOdd L₁ L₂ h hm u, v⟫ := by
  rw [← perOddToPerH.inner_map_map, ← perOddToPerH.inner_map_map]
  simp only [perOddToPerH_embedPerOdd, inner_PerH]
  refine tsum_congr fun k ↦ ?_
  simp only [embedPerH_apply_coeff, map_mul, Complex.conj_ofReal]
  congr 1; ring

/-- The one-step embeddings `embedPerOdd (1 ≤ 2)` and `embedPerOdd (2 ≤ 3)` coincide on
`PerOddH`. -/
theorem embedPerOdd_one_two_eq_two_three (L₁ L₂ h : ℝ) (u : PerOddH) :
    embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2) u = embedPerOdd L₁ L₂ h (by omega : 2 ≤ 3) u := by
  apply perOddToPerH.injective
  ext k
  simp only [perOddToPerH_embedPerOdd, embedPerH_apply_coeff, embedFactor_succ]

/-- Parity preservation for $H^2 \times H^1 \to H^1$: even times odd is odd. -/
theorem mulH2H1_mem_perOdd_of_even_odd {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u : PerEvenH) (v : PerOddH) :
    (mulH2H1 L₁ L₂ h hL₁ hL₂ hh (perEvenToPerH u) (perOddToPerH v)).1 ∈ perOddHSubmodule := by
  refine ⟨(mulH2H1 L₁ L₂ h hL₁ hL₂ hh (perEvenToPerH u) (perOddToPerH v)).2, fun k ↦ ?_⟩
  have hw := sobolevWeight_pos L₁ L₂ h 1 k
  have h1 := modeCoeff_mulH2H1 hL₁ hL₂ hh (perEvenToPerH u) (perOddToPerH v) (flipZ k)
  have h2 := modeCoeff_mulH2H1 hL₁ hL₂ hh (perEvenToPerH u) (perOddToPerH v) k
  have hfz := fourierConv_flipZ (s₁ := 1) (s₂ := -1)
    (fun l ↦ by simpa using modeCoeff_flipZ_of_even L₁ L₂ h 2 u l)
    (fun l ↦ by simpa using modeCoeff_flipZ_of_odd L₁ L₂ h 1 v l) k
  simp only [one_mul, neg_mul, mul_neg] at hfz
  rw [hfz, ← h2] at h1
  simp only [modeCoeff_def, sobolevWeight_flipZ] at h1
  have hne : ((Real.sqrt (sobolevWeight L₁ L₂ h 1 k) : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw).ne')
  rw [← mul_neg] at h1
  exact mul_left_cancel₀ hne h1

/-- Parity preservation for $H^2 \times H^1 \to H^1$: odd times even is odd. -/
theorem mulH2H1_mem_perOdd_of_odd_even {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u : PerOddH) (v : PerEvenH) :
    (mulH2H1 L₁ L₂ h hL₁ hL₂ hh (perOddToPerH u) (perEvenToPerH v)).1 ∈ perOddHSubmodule := by
  refine ⟨(mulH2H1 L₁ L₂ h hL₁ hL₂ hh (perOddToPerH u) (perEvenToPerH v)).2, fun k ↦ ?_⟩
  have hw := sobolevWeight_pos L₁ L₂ h 1 k
  have h1 := modeCoeff_mulH2H1 hL₁ hL₂ hh (perOddToPerH u) (perEvenToPerH v) (flipZ k)
  have h2 := modeCoeff_mulH2H1 hL₁ hL₂ hh (perOddToPerH u) (perEvenToPerH v) k
  have hfz := fourierConv_flipZ (s₁ := -1) (s₂ := 1)
    (fun l ↦ by simpa using modeCoeff_flipZ_of_odd L₁ L₂ h 2 u l)
    (fun l ↦ by simpa using modeCoeff_flipZ_of_even L₁ L₂ h 1 v l) k
  simp only [one_mul, neg_mul] at hfz
  rw [hfz, ← h2] at h1
  simp only [modeCoeff_def, sobolevWeight_flipZ] at h1
  have hne : ((Real.sqrt (sobolevWeight L₁ L₂ h 1 k) : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hw).ne')
  rw [← mul_neg] at h1
  exact mul_left_cancel₀ hne h1

/-- Modal second partial derivative $\partial_j^2$ on `PerOddH`, preserving vertical oddness for
every coordinate direction $j \in \mathrm{Fin}\,3$. -/
def lapModeOdd (L₁ L₂ h : ℝ) (j : Fin 3) : PerOddH →L[ℝ] PerOddH :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨(derivMode L₁ L₂ h j (derivMode L₁ L₂ h j (perOddToPerH u))).1,
         (derivMode L₁ L₂ h j (derivMode L₁ L₂ h j (perOddToPerH u))).2, fun k ↦ by
           rw [derivMode_apply_coeff, derivMode_apply_coeff, derivMode_apply_coeff,
             derivMode_apply_coeff, perOddToPerH_val]
           have hsq : derivFactor L₁ L₂ h j (flipZ k) * derivFactor L₁ L₂ h j (flipZ k) =
               derivFactor L₁ L₂ h j k * derivFactor L₁ L₂ h j k := by
             fin_cases j
             · simp only [derivFactor_def, freqVec_flipZ, freqSq_flipZ, Fin.zero_eta,
                 Fin.reduceEq, ↓reduceIte]
             · simp only [derivFactor_def, freqVec_flipZ, freqSq_flipZ, Fin.mk_one,
                 Fin.reduceEq, ↓reduceIte]
             · simp only [derivFactor_def, freqVec_flipZ, freqSq_flipZ, Fin.reduceFinMk,
                 ↓reduceIte, Complex.ofReal_neg]
               ring
           calc derivFactor L₁ L₂ h j (flipZ k) *
                  (derivFactor L₁ L₂ h j (flipZ k) * u.1 (flipZ k))
             _ = (derivFactor L₁ L₂ h j (flipZ k) * derivFactor L₁ L₂ h j (flipZ k)) *
                   (-u.1 k) := by rw [u.2.2 k]; ring
             _ = -(derivFactor L₁ L₂ h j k * (derivFactor L₁ L₂ h j k * u.1 k)) := by
                   rw [hsq]; ring⟩
      map_add' := fun u v ↦ by
        ext k
        simp only [Submodule.coe_add, lp.coeFn_add, Pi.add_apply]
        change (derivMode L₁ L₂ h j (derivMode L₁ L₂ h j (perOddToPerH (u + v)))).1 k =
          (derivMode L₁ L₂ h j (derivMode L₁ L₂ h j (perOddToPerH u))).1 k +
          (derivMode L₁ L₂ h j (derivMode L₁ L₂ h j (perOddToPerH v))).1 k
        simp only [map_add]; rfl
      map_smul' := fun c u ↦ by
        ext k
        simp only [Submodule.coe_smul_of_tower, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        change (derivMode L₁ L₂ h j (derivMode L₁ L₂ h j (perOddToPerH (c • u)))).1 k =
          c • (derivMode L₁ L₂ h j (derivMode L₁ L₂ h j (perOddToPerH u))).1 k
        simp only [map_smul]; rfl }
    1 fun u ↦ by
      rw [one_mul]
      change ‖derivMode L₁ L₂ h j (derivMode L₁ L₂ h j (perOddToPerH u))‖ ≤ ‖perOddToPerH u‖
      exact (norm_derivMode_le L₁ L₂ h j _).trans (norm_derivMode_le L₁ L₂ h j _)

@[simp] theorem perOddToPerH_lapModeOdd (L₁ L₂ h : ℝ) (j : Fin 3) (u : PerOddH) :
    perOddToPerH (lapModeOdd L₁ L₂ h j u) =
      derivMode L₁ L₂ h j (derivMode L₁ L₂ h j (perOddToPerH u)) := rfl

theorem norm_lapModeOdd_le_derivModeOdd (L₁ L₂ h : ℝ) (j : Fin 3) (u : PerOddH) :
    ‖lapModeOdd L₁ L₂ h j u‖ ≤ ‖derivModeOdd L₁ L₂ h j u‖ := by
  change ‖derivMode L₁ L₂ h j (derivMode L₁ L₂ h j (perOddToPerH u))‖ ≤
    ‖derivMode L₁ L₂ h j (perOddToPerH u)‖
  exact norm_derivMode_le L₁ L₂ h j _

/-- Integration by parts for second modal derivatives in `PerOddH`:
$\langle \partial_j u, \partial_j v \rangle = -\langle \partial_j^2 u, v \rangle$. -/
theorem inner_derivModeOdd_eq_neg_lapModeOdd (L₁ L₂ h : ℝ) (j : Fin 3) (u v : PerOddH) :
    ⟪derivModeOdd L₁ L₂ h j u, derivModeOdd L₁ L₂ h j v⟫ = -⟪lapModeOdd L₁ L₂ h j u, v⟫ := by
  rw [← perOddToPerH.inner_map_map, perOddToPerH_lapModeOdd]
  simp only [derivModeOdd_apply, inner_PerH, ← tsum_neg]
  refine tsum_congr fun k ↦ ?_
  simp only [derivMode_apply_coeff, derivFactor_def, map_mul, map_div₀, Complex.conj_I,
    Complex.conj_ofReal]
  rw [← Complex.neg_re]
  congr 1; ring

/-- Three-component $H^2$ velocity tuple assembled from horizontal $H^3$ components `u0, u1` and
vertical $H^2$ component `u2`. -/
def velVec (L₁ L₂ h : ℝ) (u0 u1 u2 : PerH) (j : Fin 3) : PerH :=
  match j with
  | ⟨0, _⟩ => embedPerH L₁ L₂ h (by omega : 2 ≤ 3) u0
  | ⟨1, _⟩ => embedPerH L₁ L₂ h (by omega : 2 ≤ 3) u1
  | ⟨2, _⟩ => u2

@[simp] theorem velVec_zero (L₁ L₂ h : ℝ) (u0 u1 u2 : PerH) :
    velVec L₁ L₂ h u0 u1 u2 0 = embedPerH L₁ L₂ h (by omega : 2 ≤ 3) u0 := rfl

@[simp] theorem velVec_one (L₁ L₂ h : ℝ) (u0 u1 u2 : PerH) :
    velVec L₁ L₂ h u0 u1 u2 1 = embedPerH L₁ L₂ h (by omega : 2 ≤ 3) u1 := rfl

@[simp] theorem velVec_two (L₁ L₂ h : ℝ) (u0 u1 u2 : PerH) :
    velVec L₁ L₂ h u0 u1 u2 2 = u2 := rfl

/-- Modal convection operator $u \mapsto (\mathbf{v} \cdot \nabla) u$ from $H^3$ to $H^1$. -/
def convH1 (L₁ L₂ h : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (vel : Fin 3 → PerH) (u : PerH) : PerH :=
  ∑ j : Fin 3, mulH2H1 L₁ L₂ h hL₁ hL₂ hh (vel j)
    (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (derivMode L₁ L₂ h j u))

theorem convH1_def {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (vel : Fin 3 → PerH) (u : PerH) :
    convH1 L₁ L₂ h hL₁ hL₂ hh vel u =
      ∑ j : Fin 3, mulH2H1 L₁ L₂ h hL₁ hL₂ hh (vel j)
        (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (derivMode L₁ L₂ h j u)) := rfl

/-- Parity-preserving modal convection operator on `PerOddH` ($H^3 \to H^1$). -/
def convOddH1 (L₁ L₂ h : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u0 u1 : PerEvenH) (u2 : PerOddH) (u : PerOddH) : PerOddH :=
  ⟨(convH1 L₁ L₂ h hL₁ hL₂ hh
      (velVec L₁ L₂ h (perEvenToPerH u0) (perEvenToPerH u1) (perOddToPerH u2))
      (perOddToPerH u)).1, by
    have hef (m n : ℕ) (k : Fin 3 → ℤ) :
        embedFactor L₁ L₂ h m n (flipZ k) = embedFactor L₁ L₂ h m n k := by
      simp only [embedFactor_def, sobolevWeight_flipZ]
    have h0 : (mulH2H1 L₁ L₂ h hL₁ hL₂ hh
        (perEvenToPerH ⟨(embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perEvenToPerH u0)).1,
          (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perEvenToPerH u0)).2, fun k ↦ by
            rw [embedPerH_apply_coeff, embedPerH_apply_coeff, hef,
              perEvenToPerH_val, u0.2.2 k]⟩)
        (perOddToPerH (embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)
          (derivModeOddHoriz L₁ L₂ h 0 u)))).1 ∈ perOddHSubmodule :=
      mulH2H1_mem_perOdd_of_even_odd hL₁ hL₂ hh _ _
    have h1 : (mulH2H1 L₁ L₂ h hL₁ hL₂ hh
        (perEvenToPerH ⟨(embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perEvenToPerH u1)).1,
          (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perEvenToPerH u1)).2, fun k ↦ by
            rw [embedPerH_apply_coeff, embedPerH_apply_coeff, hef,
              perEvenToPerH_val, u1.2.2 k]⟩)
        (perOddToPerH (embedPerOdd L₁ L₂ h (by omega : 1 ≤ 2)
          (derivModeOddHoriz L₁ L₂ h 1 u)))).1 ∈ perOddHSubmodule :=
      mulH2H1_mem_perOdd_of_even_odd hL₁ hL₂ hh _ _
    have h2 : (mulH2H1 L₁ L₂ h hL₁ hL₂ hh (perOddToPerH u2)
        (perEvenToPerH ⟨(embedPerH L₁ L₂ h (by omega : 1 ≤ 2)
            (derivMode L₁ L₂ h 2 (perOddToPerH u))).1,
          (embedPerH L₁ L₂ h (by omega : 1 ≤ 2)
            (derivMode L₁ L₂ h 2 (perOddToPerH u))).2, fun k ↦ by
            rw [embedPerH_apply_coeff, embedPerH_apply_coeff, hef]
            have hev := (derivMode_mem_perEven_of_odd L₁ L₂ h u).2 k
            rw [hev]⟩)).1 ∈ perOddHSubmodule :=
      mulH2H1_mem_perOdd_of_odd_even hL₁ hL₂ hh _ _
    have hsum := perOddHSubmodule.add_mem (perOddHSubmodule.add_mem h0 h1) h2
    have heq : (convH1 L₁ L₂ h hL₁ hL₂ hh
        (velVec L₁ L₂ h (perEvenToPerH u0) (perEvenToPerH u1) (perOddToPerH u2))
        (perOddToPerH u)).1 =
      (mulH2H1 L₁ L₂ h hL₁ hL₂ hh (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perEvenToPerH u0))
          (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (derivMode L₁ L₂ h 0 (perOddToPerH u)))).1 +
      (mulH2H1 L₁ L₂ h hL₁ hL₂ hh (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) (perEvenToPerH u1))
          (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (derivMode L₁ L₂ h 1 (perOddToPerH u)))).1 +
      (mulH2H1 L₁ L₂ h hL₁ hL₂ hh (perOddToPerH u2)
          (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (derivMode L₁ L₂ h 2 (perOddToPerH u)))).1 := by
      simp only [convH1, Fin.sum_univ_three, velVec_zero, velVec_one, velVec_two,
        Submodule.coe_add]
    rw [heq]; exact hsum⟩

@[simp] theorem perOddToPerH_convOddH1 {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u0 u1 : PerEvenH) (u2 u : PerOddH) :
    perOddToPerH (convOddH1 L₁ L₂ h hL₁ hL₂ hh u0 u1 u2 u) =
      convH1 L₁ L₂ h hL₁ hL₂ hh
        (velVec L₁ L₂ h (perEvenToPerH u0) (perEvenToPerH u1) (perOddToPerH u2))
        (perOddToPerH u) := rfl

theorem norm_convH1_le {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (vel : Fin 3 → PerH) (u : PerH) :
    ‖convH1 L₁ L₂ h hL₁ hL₂ hh vel u‖ ≤
      4 * perSobolevConst L₁ L₂ h * (∑ j : Fin 3, ‖vel j‖) *
        ‖embedPerH L₁ L₂ h (by omega : 2 ≤ 3) u‖ := by
  have hCS := (perSobolevConst_pos hL₁ hL₂ hh).le
  have hterm (j : Fin 3) :
      ‖mulH2H1 L₁ L₂ h hL₁ hL₂ hh (vel j)
          (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (derivMode L₁ L₂ h j u))‖ ≤
        4 * perSobolevConst L₁ L₂ h * ‖vel j‖ * ‖embedPerH L₁ L₂ h (by omega : 2 ≤ 3) u‖ := by
    rw [derivMode_comm_embedPerH L₁ L₂ h j (by omega : 1 ≤ 2) u]
    calc ‖mulH2H1 L₁ L₂ h hL₁ hL₂ hh (vel j)
            (derivMode L₁ L₂ h j (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) u))‖
      _ ≤ 4 * perSobolevConst L₁ L₂ h * ‖vel j‖ *
            ‖derivMode L₁ L₂ h j (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) u)‖ :=
          norm_mulH2H1_le hL₁ hL₂ hh _ _
      _ ≤ 4 * perSobolevConst L₁ L₂ h * ‖vel j‖ * ‖embedPerH L₁ L₂ h (by omega : 2 ≤ 3) u‖ :=
          mul_le_mul_of_nonneg_left (norm_derivMode_le L₁ L₂ h j _) (by positivity)
  calc ‖convH1 L₁ L₂ h hL₁ hL₂ hh vel u‖
    _ ≤ ∑ j : Fin 3, ‖mulH2H1 L₁ L₂ h hL₁ hL₂ hh (vel j)
          (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (derivMode L₁ L₂ h j u))‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin 3, 4 * perSobolevConst L₁ L₂ h * ‖vel j‖ *
          ‖embedPerH L₁ L₂ h (by omega : 2 ≤ 3) u‖ := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = 4 * perSobolevConst L₁ L₂ h * (∑ j : Fin 3, ‖vel j‖) *
          ‖embedPerH L₁ L₂ h (by omega : 2 ≤ 3) u‖ := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]

/-- First modal derivative of convection lifted to order $H^1$ via `mulH2H1`. -/
def convD1 (L₁ L₂ h : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u0 u1 u2 : PerH) (a : Fin 3) (u : PerH) : PerH :=
  mulH2H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h a u0)
      (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (derivMode L₁ L₂ h 0 u)) +
    mulH2H1 L₁ L₂ h hL₁ hL₂ hh (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) u0)
      (derivMode L₁ L₂ h a (derivMode L₁ L₂ h 0 u)) +
    mulH2H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h a u1)
      (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (derivMode L₁ L₂ h 1 u)) +
    mulH2H1 L₁ L₂ h hL₁ hL₂ hh (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) u1)
      (derivMode L₁ L₂ h a (derivMode L₁ L₂ h 1 u)) +
    mulH2H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h 2 u) (derivMode L₁ L₂ h a u2) +
    mulH2H1 L₁ L₂ h hL₁ hL₂ hh u2 (derivMode L₁ L₂ h a (derivMode L₁ L₂ h 2 u))

/-- Exact $L^2$ identification $\iota_{0 \le 1}(\mathrm{convD1}_a(u)) =
\partial_a(\mathrm{convH1}(u))$. -/
theorem embedPerH_convD1 {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u0 u1 u2 : PerH) (a : Fin 3) (u : PerH) :
    embedPerH L₁ L₂ h (Nat.zero_le 1) (convD1 L₁ L₂ h hL₁ hL₂ hh u0 u1 u2 a u) =
      derivMode L₁ L₂ h a (convH1 L₁ L₂ h hL₁ hL₂ hh (velVec L₁ L₂ h u0 u1 u2) u) := by
  simp only [convD1, convH1, Fin.sum_univ_three, velVec_zero, velVec_one, velVec_two,
    map_add, embedPerH_mulH2H1 hL₁ hL₂ hh, derivMode_mulH2H1 hL₁ hL₂ hh]
  have h1a (w v : PerH) :
      mulH2L2 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h a w)
          (embedPerH L₁ L₂ h (Nat.zero_le 1) (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) v)) =
        mulH1H1 L₁ L₂ h hL₁ hL₂ hh
          (derivMode L₁ L₂ h a (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) w))
          (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) v) := by
    rw [mulH2L2_embedPerH hL₁ hL₂ hh, derivMode_comm_embedPerH L₁ L₂ h a (by omega : 1 ≤ 2) w]
  have h1b (w v : PerH) :
      mulH2L2 L₁ L₂ h hL₁ hL₂ hh w (embedPerH L₁ L₂ h (Nat.zero_le 1) (derivMode L₁ L₂ h a v)) =
        mulH2L2 L₁ L₂ h hL₁ hL₂ hh w
          (derivMode L₁ L₂ h a (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) v)) := by
    rw [derivMode_comm_embedPerH L₁ L₂ h a (Nat.zero_le 1) v]
  have h2a :
      mulH2L2 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h 2 u)
          (embedPerH L₁ L₂ h (Nat.zero_le 1) (derivMode L₁ L₂ h a u2)) =
        mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h a u2)
          (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (derivMode L₁ L₂ h 2 u)) := by
    rw [mulH2L2_embedPerH hL₁ hL₂ hh, mulH1H1_comm hL₁ hL₂ hh]
  rw [h1a u0, h1b, h1a u1, h1b, h2a, h1b]
  abel

/-- Second modal derivative of convection at order $L^2$. -/
def convD2 (L₁ L₂ h : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u0 u1 u2 : PerH) (a b : Fin 3) (u : PerH) : PerH :=
  derivMode L₁ L₂ h b (convD1 L₁ L₂ h hL₁ hL₂ hh u0 u1 u2 a u)

/-- Exact mode coefficient identity for `convD2`. -/
theorem modeCoeff_convD2 {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u0 u1 u2 : PerH) (a b : Fin 3) (u : PerH) (k : Fin 3 → ℤ) :
    modeCoeff L₁ L₂ h 0 (convD2 L₁ L₂ h hL₁ hL₂ hh u0 u1 u2 a b u) k =
      (Complex.I * (freqVec L₁ L₂ h k b : ℂ)) * (Complex.I * (freqVec L₁ L₂ h k a : ℂ)) *
        modeCoeff L₁ L₂ h 1 (convH1 L₁ L₂ h hL₁ hL₂ hh (velVec L₁ L₂ h u0 u1 u2) u) k := by
  rw [convD2, modeCoeff_derivMode,
    ← modeCoeff_embedPerH L₁ L₂ h (Nat.zero_le 1) (convD1 L₁ L₂ h hL₁ hL₂ hh u0 u1 u2 a u) k,
    embedPerH_convD1 hL₁ hL₂ hh, modeCoeff_derivMode]
  simp only [zero_add]
  ring

/-- The $H^2$-weighted modal convection bilinear form on $H^3 \times H^3$. -/
def convFormH2 (L₁ L₂ h : ℝ) (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u0 u1 u2 : PerH) (u v : PerH) : ℝ :=
  ⟪embedPerH L₁ L₂ h (Nat.zero_le 1)
      (convH1 L₁ L₂ h hL₁ hL₂ hh (velVec L₁ L₂ h u0 u1 u2) u),
    embedPerH L₁ L₂ h (Nat.zero_le 3) v⟫ +
  2 * ∑ a : Fin 3,
    ⟪derivMode L₁ L₂ h a (convH1 L₁ L₂ h hL₁ hL₂ hh (velVec L₁ L₂ h u0 u1 u2) u),
      embedPerH L₁ L₂ h (Nat.zero_le 1)
        (derivMode L₁ L₂ h a (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) v))⟫ +
  ∑ a : Fin 3, ∑ b : Fin 3,
    ⟪convD2 L₁ L₂ h hL₁ hL₂ hh u0 u1 u2 a b u,
      derivMode L₁ L₂ h b (derivMode L₁ L₂ h a (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) v))⟫

/-- Exact Riesz identification of `convFormH2`: under the canonical $H^m$ weighting on `PerH`,
`convFormH2 u0 u1 u2 u v = ⟪convH1 vel u, v⟫`. -/
theorem convFormH2_eq_inner_convH1 {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u0 u1 u2 u v : PerH) :
    convFormH2 L₁ L₂ h hL₁ hL₂ hh u0 u1 u2 u v =
      ⟪convH1 L₁ L₂ h hL₁ hL₂ hh (velVec L₁ L₂ h u0 u1 u2) u, v⟫ := by
  let c : PerH := convH1 L₁ L₂ h hL₁ hL₂ hh (velVec L₁ L₂ h u0 u1 u2) u
  have hs_ip (x y : PerH) : Summable fun k ↦ (starRingEnd ℂ (x.1 k) * y.1 k).re := by
    refine Summable.of_norm_bounded (g := fun k ↦ (‖x.1 k‖ ^ 2 + ‖y.1 k‖ ^ 2) / 2)
      (((hasSum_norm_sq_L2Freq x.1).summable.add
        (hasSum_norm_sq_L2Freq y.1).summable).div_const 2) fun k ↦ ?_
    have hre : |(starRingEnd ℂ (x.1 k) * y.1 k).re| ≤ ‖starRingEnd ℂ (x.1 k) * y.1 k‖ :=
      Complex.abs_re_le_norm _
    rw [norm_mul, Complex.norm_conj] at hre
    rw [Real.norm_eq_abs]
    nlinarith [sq_nonneg (‖x.1 k‖ - ‖y.1 k‖)]
  rw [convFormH2]
  simp only [inner_PerH]
  rw [← Summable.tsum_finsetSum fun a _ ↦ hs_ip _ _, ← tsum_mul_left]
  have hs1 : Summable fun k ↦ ∑ a : Fin 3,
      (starRingEnd ℂ ((derivMode L₁ L₂ h a c).1 k) *
        (embedPerH L₁ L₂ h (Nat.zero_le 1)
          (derivMode L₁ L₂ h a (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) v))).1 k).re :=
    summable_sum fun a _ ↦ hs_ip _ _
  have hs2 : Summable fun k ↦ ∑ a : Fin 3, ∑ b : Fin 3,
      (starRingEnd ℂ ((convD2 L₁ L₂ h hL₁ hL₂ hh u0 u1 u2 a b u).1 k) *
        (derivMode L₁ L₂ h b
          (derivMode L₁ L₂ h a (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) v))).1 k).re :=
    summable_sum fun a _ ↦ summable_sum fun b _ ↦ hs_ip _ _
  have hts2 : ∀ a : Fin 3,
      ∑' k, ∑ b : Fin 3,
        (starRingEnd ℂ ((convD2 L₁ L₂ h hL₁ hL₂ hh u0 u1 u2 a b u).1 k) *
          (derivMode L₁ L₂ h b
            (derivMode L₁ L₂ h a (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) v))).1 k).re =
      ∑ b : Fin 3, ∑' k,
        (starRingEnd ℂ ((convD2 L₁ L₂ h hL₁ hL₂ hh u0 u1 u2 a b u).1 k) *
          (derivMode L₁ L₂ h b
            (derivMode L₁ L₂ h a (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) v))).1 k).re :=
    fun a ↦ Summable.tsum_finsetSum fun b _ ↦ hs_ip _ _
  simp_rw [← hts2]
  rw [← Summable.tsum_finsetSum fun a _ ↦ summable_sum fun b _ ↦ hs_ip _ _,
    ← (hs_ip _ _).tsum_add (hs1.mul_left 2),
    ← ((hs_ip _ _).add (hs1.mul_left 2)).tsum_add hs2]
  refine tsum_congr fun k ↦ ?_
  set W : ℝ := 1 + freqSq L₁ L₂ h k
  have hW : 0 < W := by linarith [freqSq_nonneg L₁ L₂ h k]
  have he01 : embedFactor L₁ L₂ h 0 1 k = (Real.sqrt W)⁻¹ := by
    rw [embedFactor_succ, Real.sqrt_inv]
  have he23 : embedFactor L₁ L₂ h 2 3 k = (Real.sqrt W)⁻¹ := by
    rw [embedFactor_succ, Real.sqrt_inv]
  have he03 : embedFactor L₁ L₂ h 0 3 k = (W * Real.sqrt W)⁻¹ := by
    simp only [embedFactor_def, sobolevWeight_def, pow_zero, one_div]
    rw [Real.sqrt_inv]
    congr 1
    have hpow : W ^ 3 = W ^ 2 * W := by ring
    rw [hpow, Real.sqrt_mul (sq_nonneg W), Real.sqrt_sq hW.le]
  have hinv4 : (Real.sqrt W)⁻¹ * (Real.sqrt W)⁻¹ * (Real.sqrt W)⁻¹ * (Real.sqrt W)⁻¹ =
      (W ^ 2)⁻¹ := by
    have hsq : Real.sqrt W * Real.sqrt W = W := Real.mul_self_sqrt hW.le
    rw [← mul_inv, ← mul_inv, ← mul_inv]
    congr 1
    calc Real.sqrt W * Real.sqrt W * Real.sqrt W * Real.sqrt W
      _ = (Real.sqrt W * Real.sqrt W) * (Real.sqrt W * Real.sqrt W) := by ring
      _ = W * W := by rw [hsq]
      _ = W ^ 2 := (sq W).symm
  have hI2 : (-Complex.I) * Complex.I = 1 := by
    rw [neg_mul, Complex.I_mul_I, neg_neg]
  have ht0 :
      (starRingEnd ℂ ((embedPerH L₁ L₂ h (Nat.zero_le 1) c).1 k) *
        (embedPerH L₁ L₂ h (Nat.zero_le 3) v).1 k).re =
      (W ^ 2)⁻¹ * (starRingEnd ℂ (c.1 k) * v.1 k).re := by
    simp only [embedPerH_apply_coeff, he01, he03, map_mul, Complex.conj_ofReal]
    have hprod : (((Real.sqrt W)⁻¹ : ℝ) : ℂ) * (((W * Real.sqrt W)⁻¹ : ℝ) : ℂ) =
        (((W ^ 2)⁻¹ : ℝ) : ℂ) := by
      norm_cast
      rw [← mul_inv]
      congr 1
      calc Real.sqrt W * (W * Real.sqrt W) = W * (Real.sqrt W * Real.sqrt W) := by ring
        _ = W * W := by rw [Real.mul_self_sqrt hW.le]
        _ = W ^ 2 := (sq W).symm
    have hmul : (((Real.sqrt W)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (c.1 k) *
          ((((W * Real.sqrt W)⁻¹ : ℝ) : ℂ) * v.1 k) =
        (((W ^ 2)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ (c.1 k) * v.1 k) := by
      rw [← hprod]; ring
    rw [hmul, Complex.re_ofReal_mul]
  have ht1 (a : Fin 3) :
      (starRingEnd ℂ ((derivMode L₁ L₂ h a c).1 k) *
        (embedPerH L₁ L₂ h (Nat.zero_le 1)
          (derivMode L₁ L₂ h a (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) v))).1 k).re =
      freqVec L₁ L₂ h k a ^ 2 * (W ^ 2)⁻¹ * (starRingEnd ℂ (c.1 k) * v.1 k).re := by
    simp only [derivMode_apply_coeff, embedPerH_apply_coeff, he01, he23, derivFactor_def,
      map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal]
    have hinv4c : ((((Real.sqrt W)⁻¹ : ℝ) : ℂ)) ^ 4 = (((W ^ 2)⁻¹ : ℝ) : ℂ) := by
      norm_cast; rw [← hinv4]; ring
    have hmul : (-Complex.I * (freqVec L₁ L₂ h k a : ℂ) / ((Real.sqrt W : ℝ) : ℂ)) *
          starRingEnd ℂ (c.1 k) *
          ((((Real.sqrt W)⁻¹ : ℝ) : ℂ) *
            (Complex.I * (freqVec L₁ L₂ h k a : ℂ) / ((Real.sqrt W : ℝ) : ℂ) *
              ((((Real.sqrt W)⁻¹ : ℝ) : ℂ) * v.1 k))) =
        ((freqVec L₁ L₂ h k a ^ 2 * (W ^ 2)⁻¹ : ℝ) : ℂ) *
          (starRingEnd ℂ (c.1 k) * v.1 k) := by
      simp only [div_eq_mul_inv, ← Complex.ofReal_inv]
      calc (-Complex.I * (freqVec L₁ L₂ h k a : ℂ) * (((Real.sqrt W)⁻¹ : ℝ) : ℂ)) *
            starRingEnd ℂ (c.1 k) *
            ((((Real.sqrt W)⁻¹ : ℝ) : ℂ) *
              (Complex.I * (freqVec L₁ L₂ h k a : ℂ) * (((Real.sqrt W)⁻¹ : ℝ) : ℂ) *
                ((((Real.sqrt W)⁻¹ : ℝ) : ℂ) * v.1 k)))
        _ = ((-Complex.I) * Complex.I) * (freqVec L₁ L₂ h k a : ℂ) ^ 2 *
            ((((Real.sqrt W)⁻¹ : ℝ) : ℂ) ^ 4) * (starRingEnd ℂ (c.1 k) * v.1 k) := by ring
        _ = ((freqVec L₁ L₂ h k a ^ 2 * (W ^ 2)⁻¹ : ℝ) : ℂ) *
            (starRingEnd ℂ (c.1 k) * v.1 k) := by
            rw [hI2, one_mul, hinv4c]; push_cast; ring
    rw [hmul, Complex.re_ofReal_mul]
  have ht2 (a b : Fin 3) :
      (starRingEnd ℂ ((convD2 L₁ L₂ h hL₁ hL₂ hh u0 u1 u2 a b u).1 k) *
        (derivMode L₁ L₂ h b
          (derivMode L₁ L₂ h a (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) v))).1 k).re =
      freqVec L₁ L₂ h k a ^ 2 * freqVec L₁ L₂ h k b ^ 2 * (W ^ 2)⁻¹ *
        (starRingEnd ℂ (c.1 k) * v.1 k).re := by
    have hmc := modeCoeff_convD2 hL₁ hL₂ hh u0 u1 u2 a b u k
    rw [modeCoeff_zero, modeCoeff_def] at hmc
    have hw1 : Real.sqrt (sobolevWeight L₁ L₂ h 1 k) = Real.sqrt W := by
      simp [sobolevWeight_def, W]
    rw [hw1] at hmc
    change (starRingEnd ℂ ((convD2 L₁ L₂ h hL₁ hL₂ hh u0 u1 u2 a b u).1 k) * _).re = _
    rw [hmc]
    simp only [derivMode_apply_coeff, embedPerH_apply_coeff, he23, derivFactor_def,
      map_mul, Complex.conj_I, Complex.conj_ofReal, map_inv₀]
    have hinv4c : ((((Real.sqrt W)⁻¹ : ℝ) : ℂ)) ^ 4 = (((W ^ 2)⁻¹ : ℝ) : ℂ) := by
      norm_cast; rw [← hinv4]; ring
    have hmul : (-Complex.I * (freqVec L₁ L₂ h k b : ℂ) *
          (-Complex.I * (freqVec L₁ L₂ h k a : ℂ)) *
          ((((Real.sqrt W : ℝ) : ℂ))⁻¹ * starRingEnd ℂ (c.1 k))) *
          (Complex.I * (freqVec L₁ L₂ h k b : ℂ) / ((Real.sqrt W : ℝ) : ℂ) *
            (Complex.I * (freqVec L₁ L₂ h k a : ℂ) / ((Real.sqrt W : ℝ) : ℂ) *
              ((((Real.sqrt W)⁻¹ : ℝ) : ℂ) * v.1 k))) =
        ((freqVec L₁ L₂ h k a ^ 2 * freqVec L₁ L₂ h k b ^ 2 * (W ^ 2)⁻¹ : ℝ) : ℂ) *
          (starRingEnd ℂ (c.1 k) * v.1 k) := by
      simp only [div_eq_mul_inv, ← Complex.ofReal_inv]
      calc (-Complex.I * (freqVec L₁ L₂ h k b : ℂ) *
            (-Complex.I * (freqVec L₁ L₂ h k a : ℂ)) *
            ((((Real.sqrt W)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (c.1 k))) *
            (Complex.I * (freqVec L₁ L₂ h k b : ℂ) * (((Real.sqrt W)⁻¹ : ℝ) : ℂ) *
              (Complex.I * (freqVec L₁ L₂ h k a : ℂ) * (((Real.sqrt W)⁻¹ : ℝ) : ℂ) *
                ((((Real.sqrt W)⁻¹ : ℝ) : ℂ) * v.1 k)))
        _ = ((-Complex.I) * Complex.I) ^ 2 * (freqVec L₁ L₂ h k a : ℂ) ^ 2 *
            (freqVec L₁ L₂ h k b : ℂ) ^ 2 * ((((Real.sqrt W)⁻¹ : ℝ) : ℂ) ^ 4) *
            (starRingEnd ℂ (c.1 k) * v.1 k) := by ring
        _ = ((freqVec L₁ L₂ h k a ^ 2 * freqVec L₁ L₂ h k b ^ 2 * (W ^ 2)⁻¹ : ℝ) : ℂ) *
            (starRingEnd ℂ (c.1 k) * v.1 k) := by
            rw [hI2, one_pow, one_mul, hinv4c]; push_cast; ring
    rw [hmul, Complex.re_ofReal_mul]
  rw [ht0]
  simp_rw [ht1, ht2]
  have hsum1 : ∑ a : Fin 3, freqVec L₁ L₂ h k a ^ 2 * (W ^ 2)⁻¹ *
        (starRingEnd ℂ (c.1 k) * v.1 k).re =
      freqSq L₁ L₂ h k * (W ^ 2)⁻¹ * (starRingEnd ℂ (c.1 k) * v.1 k).re := by
    simp_rw [← Finset.sum_mul]; rfl
  have hsum2 : ∑ a : Fin 3, ∑ b : Fin 3,
        freqVec L₁ L₂ h k a ^ 2 * freqVec L₁ L₂ h k b ^ 2 * (W ^ 2)⁻¹ *
          (starRingEnd ℂ (c.1 k) * v.1 k).re =
      freqSq L₁ L₂ h k ^ 2 * (W ^ 2)⁻¹ * (starRingEnd ℂ (c.1 k) * v.1 k).re := by
    have hinner (a : Fin 3) : ∑ b : Fin 3,
          freqVec L₁ L₂ h k a ^ 2 * freqVec L₁ L₂ h k b ^ 2 * (W ^ 2)⁻¹ *
            (starRingEnd ℂ (c.1 k) * v.1 k).re =
        freqVec L₁ L₂ h k a ^ 2 * freqSq L₁ L₂ h k * (W ^ 2)⁻¹ *
          (starRingEnd ℂ (c.1 k) * v.1 k).re := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rfl
    simp_rw [hinner, ← Finset.sum_mul]
    rw [sq (freqSq L₁ L₂ h k)]; rfl
  rw [hsum1, hsum2]
  have hfac : (W ^ 2)⁻¹ + 2 * (freqSq L₁ L₂ h k * (W ^ 2)⁻¹) +
      freqSq L₁ L₂ h k ^ 2 * (W ^ 2)⁻¹ = 1 := by
    have hW2 : W ^ 2 = 1 + 2 * freqSq L₁ L₂ h k + freqSq L₁ L₂ h k ^ 2 := by dsimp [W]; ring
    calc (W ^ 2)⁻¹ + 2 * (freqSq L₁ L₂ h k * (W ^ 2)⁻¹) + freqSq L₁ L₂ h k ^ 2 * (W ^ 2)⁻¹
      _ = (1 + 2 * freqSq L₁ L₂ h k + freqSq L₁ L₂ h k ^ 2) * (W ^ 2)⁻¹ := by ring
      _ = W ^ 2 * (W ^ 2)⁻¹ := by rw [← hW2]
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hW.ne')
  calc (W ^ 2)⁻¹ * (starRingEnd ℂ (c.1 k) * v.1 k).re +
        2 * (freqSq L₁ L₂ h k * (W ^ 2)⁻¹ * (starRingEnd ℂ (c.1 k) * v.1 k).re) +
        freqSq L₁ L₂ h k ^ 2 * (W ^ 2)⁻¹ * (starRingEnd ℂ (c.1 k) * v.1 k).re
    _ = ((W ^ 2)⁻¹ + 2 * (freqSq L₁ L₂ h k * (W ^ 2)⁻¹) +
          freqSq L₁ L₂ h k ^ 2 * (W ^ 2)⁻¹) * (starRingEnd ℂ (c.1 k) * v.1 k).re := by ring
    _ = (starRingEnd ℂ (c.1 k) * v.1 k).re := by rw [hfac, one_mul]

/-- Bilinear operator bound for `convFormH2` on $H^3 \times H^3$. -/
theorem abs_convFormH2_le {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (u0 u1 u2 u v : PerH) :
    |convFormH2 L₁ L₂ h hL₁ hL₂ hh u0 u1 u2 u v| ≤
      4 * perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖ + ‖u2‖) * ‖u‖ * ‖v‖ := by
  rw [convFormH2_eq_inner_convH1 hL₁ hL₂ hh]
  have hCS := (perSobolevConst_pos hL₁ hL₂ hh).le
  have hvel : ∑ j : Fin 3, ‖velVec L₁ L₂ h u0 u1 u2 j‖ ≤ ‖u0‖ + ‖u1‖ + ‖u2‖ := by
    rw [Fin.sum_univ_three]
    simp only [velVec_zero, velVec_one, velVec_two]
    linarith [norm_embedPerH_le L₁ L₂ h (by omega : 2 ≤ 3) u0,
      norm_embedPerH_le L₁ L₂ h (by omega : 2 ≤ 3) u1]
  calc |⟪convH1 L₁ L₂ h hL₁ hL₂ hh (velVec L₁ L₂ h u0 u1 u2) u, v⟫|
    _ ≤ ‖convH1 L₁ L₂ h hL₁ hL₂ hh (velVec L₁ L₂ h u0 u1 u2) u‖ * ‖v‖ :=
        abs_real_inner_le_norm _ _
    _ ≤ (4 * perSobolevConst L₁ L₂ h * (∑ j : Fin 3, ‖velVec L₁ L₂ h u0 u1 u2 j‖) *
          ‖embedPerH L₁ L₂ h (by omega : 2 ≤ 3) u‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (norm_convH1_le hL₁ hL₂ hh _ u) (norm_nonneg v)
    _ ≤ (4 * perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖ + ‖u2‖) * ‖u‖) * ‖v‖ := by
        gcongr
        exact norm_embedPerH_le L₁ L₂ h (by omega : 2 ≤ 3) u
    _ = 4 * perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖ + ‖u2‖) * ‖u‖ * ‖v‖ := by ring

/-- **Core $\mu$-independent Cao–Li–Titi diagonal convection estimate in $H^2$**:
for divergence-free `velVec u0 u1 u2`, `|convFormH2 u0 u1 u2 u u|` uses NO horizontal third
derivatives $\partial_0 u$ or $\partial_1 u$, only $\|u\|_{H^2}^2$ and
$\|\partial_2 u\|_{H^2} \|u\|_{H^2}$. -/
theorem abs_convFormH2_self_le {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {u0 u1 u2 : PerH}
    (hdiv : ∀ k : Fin 3 → ℤ,
      ∑ j : Fin 3, (Complex.I * (freqVec L₁ L₂ h k j : ℂ)) *
        modeCoeff L₁ L₂ h 2 (velVec L₁ L₂ h u0 u1 u2 j) k = 0)
    (u : PerH) :
    |convFormH2 L₁ L₂ h hL₁ hL₂ hh u0 u1 u2 u u| ≤
      45 * perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖ + ‖u2‖) *
          ‖embedPerH L₁ L₂ h (by omega : 2 ≤ 3) u‖ ^ 2 +
        27 * perSobolevConst L₁ L₂ h * ‖u2‖ * ‖derivMode L₁ L₂ h 2 u‖ *
          ‖embedPerH L₁ L₂ h (by omega : 2 ≤ 3) u‖ := by
  let vel : Fin 3 → PerH := velVec L₁ L₂ h u0 u1 u2
  let w : PerH := embedPerH L₁ L₂ h (by omega : 2 ≤ 3) u
  have hCS := (perSobolevConst_pos hL₁ hL₂ hh).le
  have hvel_le : ∑ j : Fin 3, ‖vel j‖ ≤ ‖u0‖ + ‖u1‖ + ‖u2‖ := by
    rw [Fin.sum_univ_three]
    simp only [vel, velVec_zero, velVec_one, velVec_two]
    linarith [norm_embedPerH_le L₁ L₂ h (by omega : 2 ≤ 3) u0,
      norm_embedPerH_le L₁ L₂ h (by omega : 2 ≤ 3) u1]
  -- Piece 0 vanishes identically by divergence-free skew-symmetry.
  have hP0 :
      ⟪embedPerH L₁ L₂ h (Nat.zero_le 1) (convH1 L₁ L₂ h hL₁ hL₂ hh vel u),
        embedPerH L₁ L₂ h (Nat.zero_le 3) u⟫ = 0 := by
    have hconv0 : embedPerH L₁ L₂ h (Nat.zero_le 1) (convH1 L₁ L₂ h hL₁ hL₂ hh vel u) =
        ∑ j : Fin 3, mulH2L2 L₁ L₂ h hL₁ hL₂ hh (vel j)
          (derivMode L₁ L₂ h j (embedPerH L₁ L₂ h (by omega : 1 ≤ 3) u)) := by
      simp only [convH1, map_sum, embedPerH_mulH2H1 hL₁ hL₂ hh]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [embedPerH_comp, derivMode_comm_embedPerH L₁ L₂ h j (Nat.zero_le 2) u]
    have hv0 : embedPerH L₁ L₂ h (Nat.zero_le 3) u =
        embedPerH L₁ L₂ h (Nat.zero_le 1) (embedPerH L₁ L₂ h (by omega : 1 ≤ 3) u) := by
      rw [embedPerH_comp]
    rw [hconv0, hv0, sum_inner]
    exact sum_inner_mulH2L2_derivMode_self_eq_zero hL₁ hL₂ hh vel hdiv _
  -- Piece 1: for each `a`, top-order term vanishes and lower-order term is `≤ C_S (∑‖vel j‖) ‖w‖²`.
  have hP1 (a : Fin 3) :
      |⟪derivMode L₁ L₂ h a (convH1 L₁ L₂ h hL₁ hL₂ hh vel u),
          embedPerH L₁ L₂ h (Nat.zero_le 1) (derivMode L₁ L₂ h a w)⟫| ≤
        perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖ + ‖u2‖) * ‖w‖ ^ 2 := by
    have hexp : derivMode L₁ L₂ h a (convH1 L₁ L₂ h hL₁ hL₂ hh vel u) =
        (∑ j : Fin 3, mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h a (vel j))
          (derivMode L₁ L₂ h j w)) +
        ∑ j : Fin 3, mulH2L2 L₁ L₂ h hL₁ hL₂ hh (vel j)
          (derivMode L₁ L₂ h j (derivMode L₁ L₂ h a w)) := by
      simp only [convH1, map_sum, derivMode_mulH2H1 hL₁ hL₂ hh, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [derivMode_comm_embedPerH L₁ L₂ h j (by omega : 1 ≤ 2) u]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [derivMode_comm_embedPerH L₁ L₂ h j (by omega : 1 ≤ 2) u, derivMode_comm]
    have hzero : ⟪∑ j : Fin 3, mulH2L2 L₁ L₂ h hL₁ hL₂ hh (vel j)
          (derivMode L₁ L₂ h j (derivMode L₁ L₂ h a w)),
        embedPerH L₁ L₂ h (Nat.zero_le 1) (derivMode L₁ L₂ h a w)⟫ = 0 := by
      rw [sum_inner]
      exact sum_inner_mulH2L2_derivMode_self_eq_zero hL₁ hL₂ hh vel hdiv (derivMode L₁ L₂ h a w)
    rw [hexp, inner_add_left, hzero, add_zero]
    have hnorm : ‖∑ j : Fin 3, mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h a (vel j))
          (derivMode L₁ L₂ h j w)‖ ≤
        perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖ + ‖u2‖) * ‖w‖ := by
      calc _ ≤ ∑ j : Fin 3, ‖mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h a (vel j))
              (derivMode L₁ L₂ h j w)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin 3, perSobolevConst L₁ L₂ h * ‖vel j‖ * ‖w‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact (norm_mulH1H1_le hL₁ hL₂ hh _ _).trans (by
              gcongr
              · exact norm_derivMode_le L₁ L₂ h a (vel j)
              · exact norm_derivMode_le L₁ L₂ h j w)
        _ = perSobolevConst L₁ L₂ h * (∑ j : Fin 3, ‖vel j‖) * ‖w‖ := by
            simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ ≤ perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖ + ‖u2‖) * ‖w‖ := by gcongr
    have hdw : ‖embedPerH L₁ L₂ h (Nat.zero_le 1) (derivMode L₁ L₂ h a w)‖ ≤ ‖w‖ :=
      (norm_embedPerH_le L₁ L₂ h (Nat.zero_le 1) _).trans (norm_derivMode_le L₁ L₂ h a w)
    calc |⟪∑ j : Fin 3, mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h a (vel j))
            (derivMode L₁ L₂ h j w),
          embedPerH L₁ L₂ h (Nat.zero_le 1) (derivMode L₁ L₂ h a w)⟫|
      _ ≤ ‖∑ j : Fin 3, mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h a (vel j))
            (derivMode L₁ L₂ h j w)‖ *
          ‖embedPerH L₁ L₂ h (Nat.zero_le 1) (derivMode L₁ L₂ h a w)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖ + ‖u2‖) * ‖w‖) * ‖w‖ :=
          mul_le_mul hnorm hdw (norm_nonneg _) (by positivity)
      _ = perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖ + ‖u2‖) * ‖w‖ ^ 2 := by ring
  -- Piece 2: top-order term vanishes; `j = 0, 1` give `‖w‖²`, `j = 2` gives `‖∂₂u‖‖w‖`.
  have hP2 (a b : Fin 3) :
      |⟪convD2 L₁ L₂ h hL₁ hL₂ hh u0 u1 u2 a b u,
          derivMode L₁ L₂ h b (derivMode L₁ L₂ h a w)⟫| ≤
        3 * perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖) * ‖w‖ ^ 2 +
          3 * perSobolevConst L₁ L₂ h * ‖u2‖ * ‖derivMode L₁ L₂ h 2 u‖ * ‖w‖ := by
    let T0 := mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h b (derivMode L₁ L₂ h a u0))
        (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (derivMode L₁ L₂ h 0 u)) +
      mulH2L2 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h a u0)
        (derivMode L₁ L₂ h b (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (derivMode L₁ L₂ h 0 u))) +
      mulH1H1 L₁ L₂ h hL₁ hL₂ hh
        (derivMode L₁ L₂ h b (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) u0))
        (derivMode L₁ L₂ h a (derivMode L₁ L₂ h 0 u))
    let T1 := mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h b (derivMode L₁ L₂ h a u1))
        (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (derivMode L₁ L₂ h 1 u)) +
      mulH2L2 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h a u1)
        (derivMode L₁ L₂ h b (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (derivMode L₁ L₂ h 1 u))) +
      mulH1H1 L₁ L₂ h hL₁ hL₂ hh
        (derivMode L₁ L₂ h b (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) u1))
        (derivMode L₁ L₂ h a (derivMode L₁ L₂ h 1 u))
    let T2 := mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h b (derivMode L₁ L₂ h 2 u))
        (derivMode L₁ L₂ h a u2) +
      mulH2L2 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h 2 u)
        (derivMode L₁ L₂ h b (derivMode L₁ L₂ h a u2)) +
      mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h b u2)
        (derivMode L₁ L₂ h a (derivMode L₁ L₂ h 2 u))
    let Top := ∑ j : Fin 3, mulH2L2 L₁ L₂ h hL₁ hL₂ hh (vel j)
        (derivMode L₁ L₂ h j (derivMode L₁ L₂ h b (derivMode L₁ L₂ h a u)))
    have hsplit : convD2 L₁ L₂ h hL₁ hL₂ hh u0 u1 u2 a b u = (T0 + T1 + T2) + Top := by
      simp only [convD2, convD1, map_add, derivMode_mulH2H1 hL₁ hL₂ hh, Top, Fin.sum_univ_three,
        vel, velVec_zero, velVec_one, velVec_two, T0, T1, T2]
      have hc (j : Fin 3) :
          derivMode L₁ L₂ h b (derivMode L₁ L₂ h a (derivMode L₁ L₂ h j u)) =
            derivMode L₁ L₂ h j (derivMode L₁ L₂ h b (derivMode L₁ L₂ h a u)) := by
        rw [derivMode_comm L₁ L₂ h a j, derivMode_comm L₁ L₂ h b j]
      rw [hc 0, hc 1, hc 2]; abel
    have htop_zero : ⟪Top, derivMode L₁ L₂ h b (derivMode L₁ L₂ h a w)⟫ = 0 := by
      have hemb : derivMode L₁ L₂ h b (derivMode L₁ L₂ h a w) =
          embedPerH L₁ L₂ h (Nat.zero_le 1) (derivMode L₁ L₂ h b (derivMode L₁ L₂ h a u)) := by
        rw [derivMode_comm_embedPerH L₁ L₂ h b (Nat.zero_le 1),
          derivMode_comm_embedPerH L₁ L₂ h a (by omega : 1 ≤ 2)]
      rw [hemb, sum_inner]
      exact sum_inner_mulH2L2_derivMode_self_eq_zero hL₁ hL₂ hh vel hdiv _
    have hhoriz_bound (uh_i : PerH) (i : Fin 3) :
        ‖mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h b (derivMode L₁ L₂ h a uh_i))
            (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (derivMode L₁ L₂ h i u)) +
          mulH2L2 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h a uh_i)
            (derivMode L₁ L₂ h b (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (derivMode L₁ L₂ h i u))) +
          mulH1H1 L₁ L₂ h hL₁ hL₂ hh
            (derivMode L₁ L₂ h b (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) uh_i))
            (derivMode L₁ L₂ h a (derivMode L₁ L₂ h i u))‖ ≤
          3 * perSobolevConst L₁ L₂ h * ‖uh_i‖ * ‖w‖ := by
      have h1 : ‖mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h b (derivMode L₁ L₂ h a uh_i))
            (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (derivMode L₁ L₂ h i u))‖ ≤
          perSobolevConst L₁ L₂ h * ‖uh_i‖ * ‖w‖ := by
        rw [derivMode_comm_embedPerH L₁ L₂ h i (by omega : 1 ≤ 2) u]
        exact (norm_mulH1H1_le hL₁ hL₂ hh _ _).trans (by
          gcongr
          · exact (norm_derivMode_le L₁ L₂ h b _).trans (norm_derivMode_le L₁ L₂ h a uh_i)
          · exact norm_derivMode_le L₁ L₂ h i w)
      have h2 : ‖mulH2L2 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h a uh_i)
            (derivMode L₁ L₂ h b
              (embedPerH L₁ L₂ h (by omega : 1 ≤ 2) (derivMode L₁ L₂ h i u)))‖ ≤
          perSobolevConst L₁ L₂ h * ‖uh_i‖ * ‖w‖ := by
        rw [derivMode_comm_embedPerH L₁ L₂ h i (by omega : 1 ≤ 2) u]
        exact (norm_mulH2L2_le hL₁ hL₂ hh _ _).trans (by
          gcongr
          · exact norm_derivMode_le L₁ L₂ h a uh_i
          · exact (norm_derivMode_le L₁ L₂ h b _).trans (norm_derivMode_le L₁ L₂ h i w))
      have h3 : ‖mulH1H1 L₁ L₂ h hL₁ hL₂ hh
            (derivMode L₁ L₂ h b (embedPerH L₁ L₂ h (by omega : 2 ≤ 3) uh_i))
            (derivMode L₁ L₂ h a (derivMode L₁ L₂ h i u))‖ ≤
          perSobolevConst L₁ L₂ h * ‖uh_i‖ * ‖w‖ := by
        rw [← derivMode_comm_embedPerH L₁ L₂ h b (by omega : 1 ≤ 2) uh_i,
          ← mulH2L2_embedPerH hL₁ hL₂ hh,
          derivMode_comm_embedPerH L₁ L₂ h a (Nat.zero_le 1),
          derivMode_comm_embedPerH L₁ L₂ h i (by omega : 1 ≤ 2) u]
        exact (norm_mulH2L2_le hL₁ hL₂ hh _ _).trans (by
          gcongr
          · exact norm_derivMode_le L₁ L₂ h b uh_i
          · exact (norm_derivMode_le L₁ L₂ h a _).trans (norm_derivMode_le L₁ L₂ h i w))
      calc _ ≤ _ + _ := norm_add_le _ _
        _ ≤ (_ + _) + _ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ 3 * perSobolevConst L₁ L₂ h * ‖uh_i‖ * ‖w‖ := by linarith
    have hT2 : ‖T2‖ ≤ 3 * perSobolevConst L₁ L₂ h * ‖u2‖ * ‖derivMode L₁ L₂ h 2 u‖ := by
      have h1 : ‖mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h b (derivMode L₁ L₂ h 2 u))
            (derivMode L₁ L₂ h a u2)‖ ≤
          perSobolevConst L₁ L₂ h * ‖u2‖ * ‖derivMode L₁ L₂ h 2 u‖ := by
        calc _ ≤ perSobolevConst L₁ L₂ h * ‖derivMode L₁ L₂ h b (derivMode L₁ L₂ h 2 u)‖ *
              ‖derivMode L₁ L₂ h a u2‖ := norm_mulH1H1_le hL₁ hL₂ hh _ _
          _ ≤ perSobolevConst L₁ L₂ h * ‖derivMode L₁ L₂ h 2 u‖ * ‖u2‖ := by
              gcongr
              · exact norm_derivMode_le L₁ L₂ h b _
              · exact norm_derivMode_le L₁ L₂ h a u2
          _ = perSobolevConst L₁ L₂ h * ‖u2‖ * ‖derivMode L₁ L₂ h 2 u‖ := by ring
      have h2 : ‖mulH2L2 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h 2 u)
            (derivMode L₁ L₂ h b (derivMode L₁ L₂ h a u2))‖ ≤
          perSobolevConst L₁ L₂ h * ‖u2‖ * ‖derivMode L₁ L₂ h 2 u‖ := by
        calc _ ≤ perSobolevConst L₁ L₂ h * ‖derivMode L₁ L₂ h 2 u‖ *
              ‖derivMode L₁ L₂ h b (derivMode L₁ L₂ h a u2)‖ := norm_mulH2L2_le hL₁ hL₂ hh _ _
          _ ≤ perSobolevConst L₁ L₂ h * ‖derivMode L₁ L₂ h 2 u‖ * ‖u2‖ := by
              gcongr
              exact (norm_derivMode_le L₁ L₂ h b _).trans (norm_derivMode_le L₁ L₂ h a u2)
          _ = perSobolevConst L₁ L₂ h * ‖u2‖ * ‖derivMode L₁ L₂ h 2 u‖ := by ring
      have h3 : ‖mulH1H1 L₁ L₂ h hL₁ hL₂ hh (derivMode L₁ L₂ h b u2)
            (derivMode L₁ L₂ h a (derivMode L₁ L₂ h 2 u))‖ ≤
          perSobolevConst L₁ L₂ h * ‖u2‖ * ‖derivMode L₁ L₂ h 2 u‖ :=
        (norm_mulH1H1_le hL₁ hL₂ hh _ _).trans (by
          gcongr
          · exact norm_derivMode_le L₁ L₂ h b u2
          · exact norm_derivMode_le L₁ L₂ h a _)
      calc ‖T2‖ ≤ _ + _ := norm_add_le _ _
        _ ≤ (_ + _) + _ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ 3 * perSobolevConst L₁ L₂ h * ‖u2‖ * ‖derivMode L₁ L₂ h 2 u‖ := by linarith
    have hnorm : ‖T0 + T1 + T2‖ ≤
        3 * perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖) * ‖w‖ +
          3 * perSobolevConst L₁ L₂ h * ‖u2‖ * ‖derivMode L₁ L₂ h 2 u‖ := by
      calc ‖T0 + T1 + T2‖ ≤ ‖T0 + T1‖ + ‖T2‖ := norm_add_le _ _
        _ ≤ (‖T0‖ + ‖T1‖) + ‖T2‖ := add_le_add (norm_add_le _ _) le_rfl
        _ ≤ (3 * perSobolevConst L₁ L₂ h * ‖u0‖ * ‖w‖ + 3 * perSobolevConst L₁ L₂ h * ‖u1‖ * ‖w‖) +
            3 * perSobolevConst L₁ L₂ h * ‖u2‖ * ‖derivMode L₁ L₂ h 2 u‖ := by
            linarith [hhoriz_bound u0 0, hhoriz_bound u1 1, hT2]
        _ = 3 * perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖) * ‖w‖ +
            3 * perSobolevConst L₁ L₂ h * ‖u2‖ * ‖derivMode L₁ L₂ h 2 u‖ := by ring
    have hdw : ‖derivMode L₁ L₂ h b (derivMode L₁ L₂ h a w)‖ ≤ ‖w‖ :=
      (norm_derivMode_le L₁ L₂ h b _).trans (norm_derivMode_le L₁ L₂ h a w)
    rw [hsplit, inner_add_left, htop_zero, add_zero]
    calc |⟪T0 + T1 + T2, derivMode L₁ L₂ h b (derivMode L₁ L₂ h a w)⟫|
      _ ≤ ‖T0 + T1 + T2‖ * ‖derivMode L₁ L₂ h b (derivMode L₁ L₂ h a w)‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (3 * perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖) * ‖w‖ +
            3 * perSobolevConst L₁ L₂ h * ‖u2‖ * ‖derivMode L₁ L₂ h 2 u‖) * ‖w‖ :=
          mul_le_mul hnorm hdw (norm_nonneg _) (by positivity)
      _ = 3 * perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖) * ‖w‖ ^ 2 +
          3 * perSobolevConst L₁ L₂ h * ‖u2‖ * ‖derivMode L₁ L₂ h 2 u‖ * ‖w‖ := by ring
  -- Combine Pieces 0, 1, 2.
  rw [convFormH2, hP0, zero_add]
  have hsum1 : |2 * ∑ a : Fin 3,
        ⟪derivMode L₁ L₂ h a (convH1 L₁ L₂ h hL₁ hL₂ hh vel u),
          embedPerH L₁ L₂ h (Nat.zero_le 1) (derivMode L₁ L₂ h a w)⟫| ≤
      6 * perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖ + ‖u2‖) * ‖w‖ ^ 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2)]
    calc 2 * |∑ a : Fin 3, _|
      _ ≤ 2 * ∑ a : Fin 3, |⟪derivMode L₁ L₂ h a (convH1 L₁ L₂ h hL₁ hL₂ hh vel u),
            embedPerH L₁ L₂ h (Nat.zero_le 1) (derivMode L₁ L₂ h a w)⟫| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) zero_le_two
      _ ≤ 2 * ∑ _a : Fin 3, perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖ + ‖u2‖) * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hP1 a) zero_le_two
      _ = 6 * perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖ + ‖u2‖) * ‖w‖ ^ 2 := by simp; ring
  have hsum2 : |∑ a : Fin 3, ∑ b : Fin 3,
        ⟪convD2 L₁ L₂ h hL₁ hL₂ hh u0 u1 u2 a b u,
          derivMode L₁ L₂ h b (derivMode L₁ L₂ h a w)⟫| ≤
      27 * perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖) * ‖w‖ ^ 2 +
        27 * perSobolevConst L₁ L₂ h * ‖u2‖ * ‖derivMode L₁ L₂ h 2 u‖ * ‖w‖ := by
    calc |∑ a : Fin 3, ∑ b : Fin 3, _|
      _ ≤ ∑ a : Fin 3, |∑ b : Fin 3, _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a : Fin 3, ∑ b : Fin 3, |⟪convD2 L₁ L₂ h hL₁ hL₂ hh u0 u1 u2 a b u,
            derivMode L₁ L₂ h b (derivMode L₁ L₂ h a w)⟫| :=
          Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin 3, ∑ _b : Fin 3,
            (3 * perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖) * ‖w‖ ^ 2 +
              3 * perSobolevConst L₁ L₂ h * ‖u2‖ * ‖derivMode L₁ L₂ h 2 u‖ * ‖w‖) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hP2 a b
      _ = 27 * perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖) * ‖w‖ ^ 2 +
            27 * perSobolevConst L₁ L₂ h * ‖u2‖ * ‖derivMode L₁ L₂ h 2 u‖ * ‖w‖ := by simp; ring
  have hnonneg : 0 ≤ 12 * perSobolevConst L₁ L₂ h * (‖u0‖ + ‖u1‖ + ‖u2‖) * ‖w‖ ^ 2 +
      27 * perSobolevConst L₁ L₂ h * ‖u2‖ * ‖w‖ ^ 2 := by positivity
  exact (abs_add_le _ _).trans ((add_le_add hsum1 hsum2).trans (by linarith))

end ConvectionForm

end TauCeti.PDE
