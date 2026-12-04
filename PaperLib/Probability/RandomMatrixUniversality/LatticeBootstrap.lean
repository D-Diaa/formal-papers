module

public import PaperLib.Probability.RandomMatrixUniversality.BootstrapStep

/-!
# Iterative Lattice Bootstrap and Optimal Strong Local Semicircle Law on the Grid

Implements the full Benaych-Georges--Knowles / Erdős--Yau--Yin iterative bootstrap on the finite
spectral lattice `gridPt`: combining `strong_bootstrap_step` (built on `BootstrapStep`) across
finitely many stages (`bootstrap_iter_on_grid`) halves the deficit exponent in `bootScale` from
`3/4` below `δ₁/2`. One final optimal bootstrap step with `averaged_bound_of_dichotomy` yields
the optimal strong local semicircle law on the spectral lattice (`strong_local_law_on_grid`).
-/

@[expose] public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

section LatticeBootstrap

private lemma measureReal_iUnion_le_card_mul' {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {ν : Measure α} [IsFiniteMeasure ν] {E : ι → Set α} {c : ℝ}
    (h : ∀ i, ν.real (E i) ≤ c) :
    ν.real (⋃ i, E i) ≤ (Fintype.card ι : ℝ) * c := by
  refine (measureReal_iUnion_le_sum E).trans ?_
  calc ∑ i : ι, ν.real (E i) ≤ ∑ _i : ι, c := Finset.sum_le_sum fun i _ ↦ h i
    _ = (Fintype.card ι : ℝ) * c := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma strong_step_fixed_N {N : ℕ} [NeZero N] {c₁ c₂ c₃ ϑ B E₀ η₀ ε δ₁ D_out : ℝ}
    {μ : UpperIdx N → Measure ℂ} [∀ q, IsProbabilityMeasure (μ q)]
    (hW : WignerProdHyp N c₁ c₂ c₃ ϑ B μ)
    (hE₀ : 0 < E₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ₁ : 0 < δ₁) (hD : 0 < D_out)
    {p p_lin p_fl : ℕ} (hp : 1 ≤ p) (hp_exp : D_out + 12 ≤ 2 * (p : ℝ) * δ₁)
    (hp_lin : 1 ≤ p_lin)
    (hplin_exp : max (4 * (p : ℝ) * (D_out + 12 + 2 * (p : ℝ) * (3 + 8 * (p : ℝ)))) D_out + 14 ≤
      (p_lin : ℝ) * δ₁)
    (hp_fl : 1 ≤ p_fl) (hpfl_exp : D_out + 12 ≤ (p_fl : ℝ) * δ₁)
    {C_in : ℝ} (hCin_pos : 0 < C_in)
    {Φ_in Ψ_bd : ℂ → ℝ}
    (hΦ_nn : ∀ z : ℂ, 0 < z.im → 0 ≤ Φ_in z)
    (hΦ_le_δ₀ : ∀ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
      Φ_in (gridPt N ε E₀ η₀ a b) ≤
        min ((1 + E₀ + max η₀ 4)⁻¹ / 4)
          (min c₁ (1 / 2) * (1 + E₀ + max η₀ 4)⁻¹ ^ 2 / 96))
    (hΨ_lo : ∀ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
      (N : ℝ) ^ δ₁ * (localScale N (gridPt N ε E₀ η₀ a b) +
        Real.sqrt (Φ_in (gridPt N ε E₀ η₀ a b) / ((N : ℝ) * gridEta N ε η₀ b))) ≤
        Ψ_bd (gridPt N ε E₀ η₀ a b))
    (hΨ_mono : ∀ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀)),
      Ψ_bd (gridPt N ε E₀ η₀ a b.castSucc) ≤ Ψ_bd (gridPt N ε E₀ η₀ a b.succ))
    (hΨ_small : ∀ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
      let c_m := (1 + E₀ + max η₀ 4)⁻¹
      let α := min c₁ (1 / 2)
      let C_im := c_m⁻¹ ^ 2 + 3
      let C_rem := 2 * c₂ * c_m⁻¹ ^ 2 + 2 * c₂ / c_m
      let C_u := (4 / α) * (Real.sqrt C_im + C_rem) + (8 * c₃ / α) * c_m⁻¹ ^ 2
      let δ₀ := min (c_m / 4) (α * c_m ^ 2 / 96)
      Ψ_bd (gridPt N ε E₀ η₀ a b) ≤ 1 ∧
        (2 : ℝ) ^ (2 * p + 1) * Ψ_bd (gridPt N ε E₀ η₀ a b) ≤ c_m / 8 ∧
        (6 + C_u) * (N : ℝ) ^ δ₁ * Ψ_bd (gridPt N ε E₀ η₀ a b) ≤ δ₀)
    (hN_schur : (2 * min c₁ (1 / 2) + 2 * c₃) / (N : ℝ) ≤ min c₁ (1 / 2) / 4)
    (hN_sq : 2 * max η₀ 4 ≤ (N : ℝ) ^ 2)
    (hN_4 :
      let c_m := (1 + E₀ + max η₀ 4)⁻¹
      let α := min c₁ (1 / 2)
      let C_im := c_m⁻¹ ^ 2 + 3
      let C_rem := 2 * c₂ * c_m⁻¹ ^ 2 + 2 * c₂ / c_m
      let C_u := (4 / α) * (Real.sqrt C_im + C_rem) + (8 * c₃ / α) * c_m⁻¹ ^ 2
      max (2 * Real.sqrt 2) C_u ≤ (N : ℝ) ^ (δ₁ / 2))
    (hN_5 :
      let c_m := (1 + E₀ + max η₀ 4)⁻¹
      let α := min c₁ (1 / 2)
      let C_im := c_m⁻¹ ^ 2 + 3
      let C_rem := 2 * c₂ * c_m⁻¹ ^ 2 + 2 * c₂ / c_m
      let C_u := (4 / α) * (Real.sqrt C_im + C_rem) + (8 * c₃ / α) * c_m⁻¹ ^ 2
      let C_res := 2 * (1 + C_rem) + (4 / c_m ^ 2) * C_u ^ 2 + 4 * c₃ * c_m⁻¹ ^ 2
      C_res ≤ (N : ℝ) ^ δ₁)
    (hP_in :
      let D_in := 4 * (p : ℝ) * (D_out + 12 + 2 * (p : ℝ) * (3 + 8 * (p : ℝ)))
      (Measure.pi μ).real {x |
        ∃ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
          (∃ i : Fin N, Φ_in (gridPt N ε E₀ η₀ a b) <
            ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
              resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)‖) ∨
          (∃ i j : Fin N, i ≠ j ∧ Φ_in (gridPt N ε E₀ η₀ a b) <
            ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i j‖)} ≤
        C_in * (N : ℝ) ^ (-D_in)) :
    let η₁ := max η₀ 4
    let c_m := (1 + E₀ + η₁)⁻¹
    let C_im := c_m⁻¹ ^ 2 + 3
    let C_grid := (2 * E₀ + 3) * (η₁ + 3)
    let C_lin := (2 * p_lin : ℝ) ^ (2 * p_lin) * (1 + momentBound ϑ B p_lin) ^ (2 * p_lin)
    let C_fl := fluctMomentConst p_fl (momentBound ϑ B (2 * p_fl))
    let C_bad := C_in + C_lin
    let M_avg := momentBound ϑ B (4 * p * (4 * p + 1))
    let C_g := fluctGoodConst p M_avg (c_m / 2) 2 C_im
    let K_b := 2 * (9 * (4 + 2 * M_avg + E₀ + η₁)) ^ (1 + 8 * p)
    let C_avg := (2 * p * (1 + 8 * p) : ℝ) ^ (2 * p) *
      ((2 * p : ℝ) ^ (2 * p) * C_im ^ (2 * p) * C_g ^ (2 * p) +
        (2 * p : ℝ) * (C_g + K_b) ^ (2 * p - 1) * K_b * η₁ ^ (4 * p) *
          C_bad ^ (1 / (4 * (p : ℝ))))
    (Measure.pi μ).real {x |
        ∃ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
          let z := gridPt N ε E₀ η₀ a b
          let mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (hermOfUpper x - z • 1)⁻¹ i i
          let r : ℝ := (N : ℝ) ^ (2 * δ₁) * (Ψ_bd z) ^ 2
          ¬((∀ i j : Fin N, i ≠ j → ‖(hermOfUpper x - z • 1)⁻¹ i j‖ ≤ Ψ_bd z) ∧
            (∀ i : Fin N, ‖(hermOfUpper x - z • 1)⁻¹ i i - mN‖ ≤ (N : ℝ) ^ δ₁ * Ψ_bd z) ∧
            (4 * Real.sqrt r ≤ ‖semicircleStabilityDenom 0 1 z‖ →
              ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤
                2 * r / ‖semicircleStabilityDenom 0 1 z‖) ∧
            (‖semicircleStabilityDenom 0 1 z‖ < 4 * Real.sqrt r →
              ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤ 5 * Real.sqrt r) ∧
            ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤ 5 * Real.sqrt r)} ≤
      (C_in + C_grid * (C_lin + C_fl + C_avg)) * (N : ℝ) ^ (-D_out) := by
  intro η₁ c_m C_im C_grid C_lin C_fl C_bad M_avg C_g K_b C_avg
  have hN1 : 1 ≤ N := NeZero.one_le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_cast1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hη₁_pos : 0 < η₁ := by dsimp only [η₁]; linarith [le_max_right η₀ 4]
  have hcm_pos : 0 < c_m := inv_pos.mpr (by dsimp only [η₁]; linarith)
  set D_in : ℝ := 4 * (p : ℝ) * (D_out + 12 + 2 * (p : ℝ) * (3 + 8 * (p : ℝ)))
  let E_in : Set (UpperIdx N → ℂ) := {x |
    ∃ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
      (∃ i : Fin N, Φ_in (gridPt N ε E₀ η₀ a b) <
        ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)‖) ∨
      (∃ i j : Fin N, i ≠ j ∧ Φ_in (gridPt N ε E₀ η₀ a b) <
        ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i j‖)}
  let B_lin (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)) (ij : Fin N × Fin N) :
      Set (UpperIdx N → ℂ) :=
    if ij.1 = ij.2 then ∅ else
    let z := gridPt N ε E₀ η₀ a b
    let A := (resolventTransform (semicircleReal 0 1) z).im + 2 * Φ_in z
    {x | (minorResEntry (hermOfUpper x) z (insert ij.1 (∅ : Finset (Fin N))) ij.2 ij.2).im ≤ A ∧
      (N : ℝ) ^ (δ₁ / 2) * Real.sqrt (A / ((N : ℝ) * gridEta N ε η₀ b)) <
        ‖∑ k ∈ Finset.univ.filter (· ∉ insert ij.1 (∅ : Finset (Fin N))),
          hermOfUpper x ij.1 k * minorResEntry (hermOfUpper x) z (insert ij.1 ∅) k ij.2‖}
  let B_fl (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)) (i : Fin N) :
      Set (UpperIdx N → ℂ) :=
    let z := gridPt N ε E₀ η₀ a b
    let A := (resolventTransform (semicircleReal 0 1) z).im + Φ_in z +
      ((N : ℝ) * gridEta N ε η₀ b)⁻¹
    {x | (∑ k ∈ Finset.univ.filter (· ∉ insert i (∅ : Finset (Fin N))),
          (minorResEntry (hermOfUpper x) z (insert i ∅) k k).im) ≤ (N : ℝ) * A ∧
      (N : ℝ) ^ (δ₁ / 2) * Real.sqrt ((N : ℝ)⁻¹ + A / ((N : ℝ) * gridEta N ε η₀ b)) <
        ‖rowColFluct μ i (fun y ↦ (minorResEntry (hermOfUpper y) z ∅ i i)⁻¹) x‖}
  let B_avg (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)) :
      Set (UpperIdx N → ℂ) :=
    {x | (N : ℝ) ^ δ₁ * (Ψ_bd (gridPt N ε E₀ η₀ a b)) ^ 2 <
      ‖(N : ℂ)⁻¹ * ∑ i : Fin N, rowColFluct μ i (fun y ↦
        (minorResEntry (hermOfUpper y) (gridPt N ε E₀ η₀ a b) ∅ i i)⁻¹) x‖}
  have hCln_nn : 0 ≤ C_lin := by
    dsimp only [C_lin]; have := momentBound_nonneg hW.hϑ hW.hB p_lin; positivity
  have hCg_nn : 0 ≤ C_grid := by dsimp only [C_grid]; positivity
  have hP_lin_pt (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)) (ij : Fin N × Fin N) :
      (Measure.pi μ).real (B_lin a b ij) ≤ C_lin * (N : ℝ) ^ (-((p_lin : ℝ) * δ₁)) := by
    dsimp only [B_lin]
    split_ifs with hij
    · simp only [measureReal_empty]; exact mul_nonneg hCln_nn (Real.rpow_nonneg hNpos.le _)
    · exact strong_step_lin_prob hW hε hp_lin a b hij
        (hΦ_nn _ (by rw [gridPt_im]; exact gridEta_pos hN1 hε b))
  have hP_Ξ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)) :
      (Measure.pi μ).real (diagOffGoodEvent N (gridPt N ε E₀ η₀ a b) (c_m / 2) 2
        ((resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)).im +
          Φ_in (gridPt N ε E₀ η₀ a b)) (Ψ_bd (gridPt N ε E₀ η₀ a b)))ᶜ ≤
      C_bad * (N : ℝ) ^ (-D_in) := by
    have hsub : (diagOffGoodEvent N (gridPt N ε E₀ η₀ a b) (c_m / 2) 2
        ((resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)).im +
          Φ_in (gridPt N ε E₀ η₀ a b)) (Ψ_bd (gridPt N ε E₀ η₀ a b)))ᶜ ⊆
        E_in ∪ ⋃ ij : Fin N × Fin N, B_lin a b ij := by
      intro x hx
      by_contra hnot
      simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
      rcases hnot with ⟨hin_not, hlin_not⟩
      apply hx
      refine diag_and_offdiag_of_in_lin hE₀ hε a b ((hΦ_le_δ₀ a b).trans (min_le_left _ _))
        (hΨ_lo a b) (le_trans (le_max_left _ _) hN_4)
        (fun i ↦ not_lt.mp fun hlt ↦ hin_not ⟨a, b, Or.inl ⟨i, hlt⟩⟩)
        (fun i j hij ↦ not_lt.mp fun hlt ↦ hin_not ⟨a, b, Or.inr ⟨i, j, hij, hlt⟩⟩)
        (fun i j hij him ↦ by
          have h := hlin_not (i, j)
          dsimp only [B_lin] at h
          simp only [hij, ↓reduceIte, Set.mem_ofPred_eq, not_and, not_lt] at h
          exact h him)
    refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
    have hlu := measureReal_iUnion_le_card_mul' (ν := Measure.pi μ) (E := B_lin a b)
      (hP_lin_pt a b)
    have hcard : (Fintype.card (Fin N × Fin N) : ℝ) = (N : ℝ) ^ (2 : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← sq, ← Real.rpow_two]
    rw [hcard] at hlu
    have hlin_le : (N : ℝ) ^ (2 : ℝ) * (C_lin * (N : ℝ) ^ (-((p_lin : ℝ) * δ₁))) ≤
        C_lin * (N : ℝ) ^ (-D_in) := by
      rw [mul_left_comm, ← Real.rpow_add hNpos]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN_cast1 (by linarith [le_max_left D_in D_out])) hCln_nn
    have hsum := add_le_add hP_in (hlu.trans hlin_le)
    rwa [← add_mul] at hsum
  have hgrid := card_grid_le hN1 hE₀ (η₀ := η₀)
  have hP_lin_all : (Measure.pi μ).real
      (⋃ q : (Fin (gridKE N E₀ + 1) × Fin (gridKEta N η₀ + 1)) × (Fin N × Fin N),
        B_lin q.1.1 q.1.2 q.2) ≤ C_grid * C_lin * (N : ℝ) ^ (-D_out) := by
    have h1 := measureReal_iUnion_le_card_mul' (ν := Measure.pi μ)
      (E := fun q : (Fin (gridKE N E₀ + 1) × Fin (gridKEta N η₀ + 1)) × (Fin N × Fin N) ↦
        B_lin q.1.1 q.1.2 q.2) (fun q ↦ hP_lin_pt q.1.1 q.1.2 q.2)
    have hcard : (Fintype.card ((Fin (gridKE N E₀ + 1) × Fin (gridKEta N η₀ + 1)) ×
        (Fin N × Fin N)) : ℝ) ≤ C_grid * (N : ℝ) ^ (12 : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      calc (((gridKE N E₀ + 1 : ℕ) : ℝ) * ((gridKEta N η₀ + 1 : ℕ) : ℝ)) * ((N : ℝ) * (N : ℝ))
          ≤ (C_grid * (N : ℝ) ^ 10) * ((N : ℝ) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hgrid (by positivity)
        _ = C_grid * (N : ℝ) ^ (12 : ℕ) := by ring
        _ = C_grid * (N : ℝ) ^ (12 : ℝ) := by
            rw [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    refine h1.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_)
    calc C_grid * (N : ℝ) ^ (12 : ℝ) * (C_lin * (N : ℝ) ^ (-((p_lin : ℝ) * δ₁)))
        = C_grid * C_lin * ((N : ℝ) ^ (12 : ℝ) * (N : ℝ) ^ (-((p_lin : ℝ) * δ₁))) := by ring
      _ = C_grid * C_lin * (N : ℝ) ^ ((12 : ℝ) + -((p_lin : ℝ) * δ₁)) := by
          rw [← Real.rpow_add hNpos]
      _ ≤ C_grid * C_lin * (N : ℝ) ^ (-D_out) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN_cast1 (by linarith [le_max_right D_in D_out]))
            (by positivity)
  have hP_fl_all : (Measure.pi μ).real
      (⋃ q : (Fin (gridKE N E₀ + 1) × Fin (gridKEta N η₀ + 1)) × Fin N,
        B_fl q.1.1 q.1.2 q.2) ≤ C_grid * C_fl * (N : ℝ) ^ (-D_out) := by
    have h1 := measureReal_iUnion_le_card_mul' (ν := Measure.pi μ)
      (E := fun q : (Fin (gridKE N E₀ + 1) × Fin (gridKEta N η₀ + 1)) × Fin N ↦
        B_fl q.1.1 q.1.2 q.2)
      (fun q ↦ strong_step_fluct_prob hW hε hp_fl q.1.1 q.1.2 q.2
        (hΦ_nn _ (by rw [gridPt_im]; exact gridEta_pos hN1 hε q.1.2)))
    have hcard : (Fintype.card ((Fin (gridKE N E₀ + 1) × Fin (gridKEta N η₀ + 1)) × Fin N) : ℝ) ≤
        C_grid * (N : ℝ) ^ (11 : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      calc (((gridKE N E₀ + 1 : ℕ) : ℝ) * ((gridKEta N η₀ + 1 : ℕ) : ℝ)) * (N : ℝ)
          ≤ (C_grid * (N : ℝ) ^ 10) * (N : ℝ) := mul_le_mul_of_nonneg_right hgrid hNpos.le
        _ = C_grid * (N : ℝ) ^ (11 : ℕ) := by ring
        _ = C_grid * (N : ℝ) ^ (11 : ℝ) := by
            rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hCfl_nn : 0 ≤ C_fl :=
      fluctMomentConst_nonneg p_fl (momentBound_nonneg hW.hϑ hW.hB (2 * p_fl))
    refine h1.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_)
    calc C_grid * (N : ℝ) ^ (11 : ℝ) * (C_fl * (N : ℝ) ^ (-((p_fl : ℝ) * δ₁)))
        = C_grid * C_fl * ((N : ℝ) ^ (11 : ℝ) * (N : ℝ) ^ (-((p_fl : ℝ) * δ₁))) := by ring
      _ = C_grid * C_fl * (N : ℝ) ^ ((11 : ℝ) + -((p_fl : ℝ) * δ₁)) := by rw [← Real.rpow_add hNpos]
      _ ≤ C_grid * C_fl * (N : ℝ) ^ (-D_out) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN_cast1 (by linarith)) (by positivity)
  have hP_avg_all : (Measure.pi μ).real
      (⋃ q : Fin (gridKE N E₀ + 1) × Fin (gridKEta N η₀ + 1), B_avg q.1 q.2) ≤
      C_grid * C_avg * (N : ℝ) ^ (-D_out) := by
    have hCbad_nn : 0 ≤ C_bad := by dsimp only [C_bad]; linarith
    have h1 := measureReal_iUnion_le_card_mul' (ν := Measure.pi μ)
      (E := fun q : Fin (gridKE N E₀ + 1) × Fin (gridKEta N η₀ + 1) ↦ B_avg q.1 q.2)
      (fun q ↦ strong_step_avg_prob hW hE₀ hε hδ₁ hp hp_exp q.1 q.2
        (hΦ_nn _ (by rw [gridPt_im]; exact gridEta_pos hN1 hε q.2)) hCbad_nn
        (hΨ_lo q.1 q.2) (hΨ_small q.1 q.2).2.1 (hP_Ξ q.1 q.2))
    have hcard : (Fintype.card (Fin (gridKE N E₀ + 1) × Fin (gridKEta N η₀ + 1)) : ℝ) ≤
        C_grid * (N : ℝ) ^ (10 : ℝ) := by
      simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
      simpa only [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using hgrid
    have hCavg_nn : 0 ≤ C_avg := by
      dsimp only [C_avg, C_g, K_b, C_im, M_avg]
      have hMnn := momentBound_nonneg hW.hϑ hW.hB (4 * p * (4 * p + 1))
      have hCg_nn' : 0 ≤ fluctGoodConst p (momentBound ϑ B (4 * p * (4 * p + 1))) (c_m / 2) 2
          (c_m⁻¹ ^ 2 + 3) := by
        rw [fluctGoodConst_def]; refine le_trans ?_ (le_max_left _ _); rw [fluctAtomBound_def]
        have : 0 ≤ max (max ((2 : ℝ) + c_m / 2 / 8) (2 / (c_m / 2))) ((2 : ℝ) ^ (2 * p)) :=
          le_trans (by positivity) (le_max_right _ _)
        positivity
      positivity
    refine h1.trans ((mul_le_mul_of_nonneg_right hcard (by positivity)).trans ?_)
    calc C_grid * (N : ℝ) ^ (10 : ℝ) * (C_avg * (N : ℝ) ^ (-(D_out + 12)))
        = C_grid * C_avg * ((N : ℝ) ^ (10 : ℝ) * (N : ℝ) ^ (-(D_out + 12))) := by ring
      _ = C_grid * C_avg * (N : ℝ) ^ ((10 : ℝ) + -(D_out + 12)) := by rw [← Real.rpow_add hNpos]
      _ ≤ C_grid * C_avg * (N : ℝ) ^ (-D_out) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hN_cast1 (by linarith)) (by positivity)
  have hsub_all : {x |
      ∃ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
        let z := gridPt N ε E₀ η₀ a b
        let mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (hermOfUpper x - z • 1)⁻¹ i i
        let r : ℝ := (N : ℝ) ^ (2 * δ₁) * (Ψ_bd z) ^ 2
        ¬((∀ i j : Fin N, i ≠ j → ‖(hermOfUpper x - z • 1)⁻¹ i j‖ ≤ Ψ_bd z) ∧
          (∀ i : Fin N, ‖(hermOfUpper x - z • 1)⁻¹ i i - mN‖ ≤ (N : ℝ) ^ δ₁ * Ψ_bd z) ∧
          (4 * Real.sqrt r ≤ ‖semicircleStabilityDenom 0 1 z‖ →
            ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤
              2 * r / ‖semicircleStabilityDenom 0 1 z‖) ∧
          (‖semicircleStabilityDenom 0 1 z‖ < 4 * Real.sqrt r →
            ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤ 5 * Real.sqrt r) ∧
          ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤ 5 * Real.sqrt r)} ⊆
      E_in ∪
        ((⋃ q : (Fin (gridKE N E₀ + 1) × Fin (gridKEta N η₀ + 1)) × (Fin N × Fin N),
            B_lin q.1.1 q.1.2 q.2) ∪
         ((⋃ q : (Fin (gridKE N E₀ + 1) × Fin (gridKEta N η₀ + 1)) × Fin N,
            B_fl q.1.1 q.1.2 q.2) ∪
          (⋃ q : Fin (gridKE N E₀ + 1) × Fin (gridKEta N η₀ + 1), B_avg q.1 q.2))) := by
    intro x hx
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    rcases hnot with ⟨hin_not, hlin_not, hfl_not, havg_not⟩
    rcases hx with ⟨a, b, hfail⟩
    have hline := strong_step_on_line hW hE₀ hε hδ₁ a
      (Φ_in := fun b' ↦ Φ_in (gridPt N ε E₀ η₀ a b'))
      (Ψ_bd := fun b' ↦ Ψ_bd (gridPt N ε E₀ η₀ a b'))
      (fun b' ↦ hΦ_le_δ₀ a b') (fun b' ↦ hΨ_lo a b') (fun b' ↦ hΨ_mono a b')
      (fun b' ↦ (hΨ_small a b').1) (fun b' ↦ (hΨ_small a b').2.2)
      hN_schur hN_sq hN_4 hN_5
      (fun b' i ↦ not_lt.mp fun hlt ↦ hin_not ⟨a, b', Or.inl ⟨i, hlt⟩⟩)
      (fun b' i j hij ↦ not_lt.mp fun hlt ↦ hin_not ⟨a, b', Or.inr ⟨i, j, hij, hlt⟩⟩)
      (fun b' i j hij him ↦ by
        have h := hlin_not ((a, b'), (i, j))
        dsimp only [B_lin] at h
        simp only [hij, ↓reduceIte, Set.mem_ofPred_eq, not_and, not_lt] at h
        exact h him)
      (fun b' i hsum ↦ by
        have h := hfl_not ((a, b'), i)
        dsimp only [B_fl] at h
        simp only [Set.mem_ofPred_eq, not_and, not_lt] at h
        exact h hsum)
      (fun b' ↦ by
        have h := havg_not (a, b')
        dsimp only [B_avg] at h
        simp only [Set.mem_ofPred_eq, not_lt] at h
        exact h)
    exact hfail (hline b)
  have hPin_out : (Measure.pi μ).real E_in ≤ C_in * (N : ℝ) ^ (-D_out) :=
    hP_in.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN_cast1 (by
        have hp1 : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
        have h3 : (0 : ℝ) ≤ 2 * (p : ℝ) * (3 + 8 * (p : ℝ)) := by positivity
        dsimp only [D_in]; nlinarith)) hCin_pos.le)
  refine (measureReal_mono hsub_all).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  refine (add_le_add hPin_out ((measureReal_union_le _ _).trans
    (add_le_add hP_lin_all ((measureReal_union_le _ _).trans
      (add_le_add hP_fl_all hP_avg_all))))).trans_eq ?_
  ring

private lemma strong_bootstrap_step {c₁ c₂ c₃ ϑ B E₀ η₀ ε δ₁ D_out : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hE₀ : 0 < E₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ₁ : 0 < δ₁) (hδ₁_le : 64 * δ₁ ≤ ε)
    (hD : 0 < D_out)
    {Φ_in Ψ_bd : ℕ → ℂ → ℝ}
    (hΦ_nn : ∀ N : ℕ, 1 ≤ N → ∀ z : ℂ, 0 < z.im → 0 ≤ Φ_in N z)
    (hΦ_dec : ∃ C_Φ > 0, ∀ N : ℕ, 1 ≤ N →
      ∀ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
        Φ_in N (gridPt N ε E₀ η₀ a b) ≤ C_Φ * (N : ℝ) ^ (-(ε / 8)))
    (hΨ_lo : ∃ N_Ψ : ℕ, ∀ N : ℕ, N_Ψ ≤ N → 1 ≤ N →
      ∀ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
        (N : ℝ) ^ δ₁ * (localScale N (gridPt N ε E₀ η₀ a b) +
          Real.sqrt (Φ_in N (gridPt N ε E₀ η₀ a b) / ((N : ℝ) * gridEta N ε η₀ b))) ≤
          Ψ_bd N (gridPt N ε E₀ η₀ a b))
    (hΨ_dec : ∃ C_Ψ > 0, ∀ N : ℕ, 1 ≤ N →
      ∀ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
        Ψ_bd N (gridPt N ε E₀ η₀ a b) ≤ C_Ψ * (N : ℝ) ^ (-(ε / 16)))
    (hΨ_mono : ∀ N : ℕ, 1 ≤ N → ∀ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀)),
      Ψ_bd N (gridPt N ε E₀ η₀ a b.castSucc) ≤ Ψ_bd N (gridPt N ε E₀ η₀ a b.succ))
    (hInput : ∀ D_in : ℝ, 0 < D_in → ∃ C > 0, ∃ N₀ : ℕ,
      ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        ∀ (μ : UpperIdx N → Measure ℂ) [∀ q, IsProbabilityMeasure (μ q)],
          WignerProdHyp N c₁ c₂ c₃ ϑ B μ →
          (Measure.pi μ).real {x |
              ∃ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
                (∃ i : Fin N, Φ_in N (gridPt N ε E₀ η₀ a b) <
                  ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
                    resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)‖) ∨
                (∃ i j : Fin N, i ≠ j ∧ Φ_in N (gridPt N ε E₀ η₀ a b) <
                  ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i j‖)} ≤
            C * (N : ℝ) ^ (-D_in)) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∀ (μ : UpperIdx N → Measure ℂ) [∀ q, IsProbabilityMeasure (μ q)],
        WignerProdHyp N c₁ c₂ c₃ ϑ B μ →
        (Measure.pi μ).real {x |
            ∃ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
              let z := gridPt N ε E₀ η₀ a b
              let mN : ℂ := (N : ℂ)⁻¹ * ∑ i : Fin N, (hermOfUpper x - z • 1)⁻¹ i i
              let r : ℝ := (N : ℝ) ^ (2 * δ₁) * (Ψ_bd N z) ^ 2
              ¬((∀ i j : Fin N, i ≠ j → ‖(hermOfUpper x - z • 1)⁻¹ i j‖ ≤ Ψ_bd N z) ∧
                (∀ i : Fin N, ‖(hermOfUpper x - z • 1)⁻¹ i i - mN‖ ≤ (N : ℝ) ^ δ₁ * Ψ_bd N z) ∧
                (4 * Real.sqrt r ≤ ‖semicircleStabilityDenom 0 1 z‖ →
                  ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤
                    2 * r / ‖semicircleStabilityDenom 0 1 z‖) ∧
                (‖semicircleStabilityDenom 0 1 z‖ < 4 * Real.sqrt r →
                  ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤ 5 * Real.sqrt r) ∧
                ‖mN - resolventTransform (semicircleReal 0 1) z‖ ≤ 5 * Real.sqrt r)} ≤
          C * (N : ℝ) ^ (-D_out) := by
  obtain ⟨C_Φ, hCΦ_pos, hΦ_dec⟩ := hΦ_dec
  obtain ⟨N_Ψ, hΨ_lo⟩ := hΨ_lo
  obtain ⟨C_Ψ, hCΨ_pos, hΨ_dec⟩ := hΨ_dec
  set η₁ : ℝ := max η₀ 4
  have hη₁_pos : 0 < η₁ := by linarith [le_max_right η₀ 4]
  set c_m : ℝ := (1 + E₀ + η₁)⁻¹
  have hcm_pos : 0 < c_m := inv_pos.mpr (by linarith)
  set α : ℝ := min c₁ (1 / 2)
  have hα_pos : 0 < α := lt_min hc₁ (by norm_num)
  set δ₀ : ℝ := min (c_m / 4) (α * c_m ^ 2 / 96)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  set C_im : ℝ := c_m⁻¹ ^ 2 + 3
  set C_rem : ℝ := 2 * c₂ * c_m⁻¹ ^ 2 + 2 * c₂ / c_m
  set C_u : ℝ := (4 / α) * (Real.sqrt C_im + C_rem) + (8 * c₃ / α) * c_m⁻¹ ^ 2
  set C_res : ℝ := 2 * (1 + C_rem) + (4 / c_m ^ 2) * C_u ^ 2 + 4 * c₃ * c_m⁻¹ ^ 2
  set p : ℕ := Nat.ceil ((D_out + 12) / (2 * δ₁)) + 1
  have hp : 1 ≤ p := Nat.le_add_left 1 _
  have hp_exp : D_out + 12 ≤ 2 * (p : ℝ) * δ₁ := by
    have h1 : (D_out + 12) / (2 * δ₁) ≤ (p : ℝ) := by
      dsimp only [p]; rw [Nat.cast_add, Nat.cast_one]
      linarith [Nat.le_ceil ((D_out + 12) / (2 * δ₁))]
    linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < 2 * δ₁)).mp h1]
  set D_in : ℝ := 4 * (p : ℝ) * (D_out + 12 + 2 * (p : ℝ) * (3 + 8 * (p : ℝ)))
  have hD_in : 0 < D_in := by positivity
  obtain ⟨C_in, hCin_pos, N_in, hIn⟩ := hInput D_in hD_in
  set p_lin : ℕ := Nat.ceil ((max D_in D_out + 14) / δ₁) + 1
  have hp_lin : 1 ≤ p_lin := Nat.le_add_left 1 _
  have hplin_exp : max D_in D_out + 14 ≤ (p_lin : ℝ) * δ₁ := by
    have h1 : (max D_in D_out + 14) / δ₁ ≤ (p_lin : ℝ) := by
      dsimp only [p_lin]; rw [Nat.cast_add, Nat.cast_one]
      linarith [Nat.le_ceil ((max D_in D_out + 14) / δ₁)]
    exact (div_le_iff₀ hδ₁).mp h1
  set p_fl : ℕ := Nat.ceil ((D_out + 12) / δ₁) + 1
  have hp_fl : 1 ≤ p_fl := Nat.le_add_left 1 _
  have hpfl_exp : D_out + 12 ≤ (p_fl : ℝ) * δ₁ := by
    have h1 : (D_out + 12) / δ₁ ≤ (p_fl : ℝ) := by
      dsimp only [p_fl]; rw [Nat.cast_add, Nat.cast_one]
      linarith [Nat.le_ceil ((D_out + 12) / δ₁)]
    exact (div_le_iff₀ hδ₁).mp h1
  set C_grid : ℝ := (2 * E₀ + 3) * (η₁ + 3)
  set C_lin : ℝ := (2 * p_lin : ℝ) ^ (2 * p_lin) * (1 + momentBound ϑ B p_lin) ^ (2 * p_lin)
  set C_fl : ℝ := fluctMomentConst p_fl (momentBound ϑ B (2 * p_fl))
  set C_bad : ℝ := C_in + C_lin
  set M_avg : ℝ := momentBound ϑ B (4 * p * (4 * p + 1))
  set C_g : ℝ := fluctGoodConst p M_avg (c_m / 2) 2 C_im
  set K_b : ℝ := 2 * (9 * (4 + 2 * M_avg + E₀ + η₁)) ^ (1 + 8 * p)
  set C_avg : ℝ := (2 * p * (1 + 8 * p) : ℝ) ^ (2 * p) *
    ((2 * p : ℝ) ^ (2 * p) * C_im ^ (2 * p) * C_g ^ (2 * p) +
      (2 * p : ℝ) * (C_g + K_b) ^ (2 * p - 1) * K_b * η₁ ^ (4 * p) *
        C_bad ^ (1 / (4 * (p : ℝ))))
  set C_tot : ℝ := max 1 (C_in + C_grid * (C_lin + C_fl + C_avg))
  obtain ⟨N₁, hN₁⟩ := exists_nat_rpow_ge (γ := 1) one_pos
    (max (4 * (2 * α + 2 * c₃) / α) (2 * η₁))
  obtain ⟨N₂, hN₂⟩ := exists_nat_rpow_ge (γ := ε / 8) (by linarith [hε.1]) (C_Φ / δ₀)
  obtain ⟨N₃, hN₃⟩ := exists_nat_rpow_ge (γ := ε / 16 - δ₁) (by linarith [hε.1])
    (max (max C_Ψ (8 * (2 : ℝ) ^ (2 * p + 1) * C_Ψ / c_m)) ((6 + C_u) * C_Ψ / δ₀))
  obtain ⟨N₄, hN₄⟩ := exists_nat_rpow_ge (γ := δ₁ / 2) (by linarith) (max (2 * Real.sqrt 2) C_u)
  obtain ⟨N₅, hN₅⟩ := exists_nat_rpow_ge (γ := δ₁) hδ₁ C_res
  refine ⟨C_tot, lt_of_lt_of_le one_pos (le_max_left _ _),
    max (max (max N_in N_Ψ) (max N₁ N₂)) (max (max N₃ N₄) N₅), fun N _ hN_ge μ _ hW ↦ ?_⟩
  have hN1 : 1 ≤ N := NeZero.one_le
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_cast1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hN_1 : max (4 * (2 * α + 2 * c₃) / α) (2 * η₁) ≤ (N : ℝ) := by
    simpa [Real.rpow_one] using hN₁ N (by omega)
  have hN_2 := hN₂ N (by omega)
  have hN_3 := hN₃ N (by omega)
  have hN_4 := hN₄ N (by omega)
  have hN_5 := hN₅ N (by omega)
  have hN_schur : (2 * α + 2 * c₃) / (N : ℝ) ≤ α / 4 := by
    rw [div_le_iff₀ hNpos]
    have h1 := (div_le_iff₀ hα_pos).mp (le_trans (le_max_left _ _) hN_1)
    nlinarith
  have hN_sq : 2 * η₁ ≤ (N : ℝ) ^ 2 := by
    have h1 : 2 * η₁ ≤ (N : ℝ) := le_trans (le_max_right _ _) hN_1
    nlinarith
  have hΦ_le_δ₀ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)) :
      Φ_in N (gridPt N ε E₀ η₀ a b) ≤ δ₀ := by
    refine (hΦ_dec N hN1 a b).trans ?_
    rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hNpos _)]
    have h1 := (div_le_iff₀ hδ₀_pos).mp hN_2
    linarith
  have hΨ_small_all (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)) :
      Ψ_bd N (gridPt N ε E₀ η₀ a b) ≤ 1 ∧
      (2 : ℝ) ^ (2 * p + 1) * Ψ_bd N (gridPt N ε E₀ η₀ a b) ≤ c_m / 8 ∧
      (6 + C_u) * (N : ℝ) ^ δ₁ * Ψ_bd N (gridPt N ε E₀ η₀ a b) ≤ δ₀ := by
    have hdec := hΨ_dec N hN1 a b
    have hpow_ge : (N : ℝ) ^ (ε / 16 - δ₁) ≤ (N : ℝ) ^ (ε / 16) :=
      Real.rpow_le_rpow_of_exponent_le hN_cast1 (by linarith)
    have h1 : Ψ_bd N (gridPt N ε E₀ η₀ a b) ≤ 1 := by
      refine hdec.trans ?_
      rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos hNpos _)]
      exact (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN_3)).trans hpow_ge
    have h2 : (2 : ℝ) ^ (2 * p + 1) * Ψ_bd N (gridPt N ε E₀ η₀ a b) ≤ c_m / 8 := by
      have hm := (div_le_iff₀ hcm_pos).mp
        ((le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN_3)).trans hpow_ge)
      calc (2 : ℝ) ^ (2 * p + 1) * Ψ_bd N (gridPt N ε E₀ η₀ a b)
          ≤ (2 : ℝ) ^ (2 * p + 1) * (C_Ψ * (N : ℝ) ^ (-(ε / 16))) :=
            mul_le_mul_of_nonneg_left hdec (by positivity)
        _ ≤ c_m / 8 := by
            rw [Real.rpow_neg hNpos.le, ← mul_assoc, ← div_eq_mul_inv,
              div_le_iff₀ (Real.rpow_pos_of_pos hNpos _)]
            linarith
    have h3 : (6 + C_u) * (N : ℝ) ^ δ₁ * Ψ_bd N (gridPt N ε E₀ η₀ a b) ≤ δ₀ := by
      have hm := (div_le_iff₀ hδ₀_pos).mp (le_trans (le_max_right _ _) hN_3)
      have hCu_nn : 0 ≤ C_u := by dsimp only [C_u, C_rem, C_im]; positivity
      calc (6 + C_u) * (N : ℝ) ^ δ₁ * Ψ_bd N (gridPt N ε E₀ η₀ a b)
          ≤ (6 + C_u) * (N : ℝ) ^ δ₁ * (C_Ψ * (N : ℝ) ^ (-(ε / 16))) :=
            mul_le_mul_of_nonneg_left hdec (by positivity)
        _ = ((6 + C_u) * C_Ψ) * ((N : ℝ) ^ δ₁ * (N : ℝ) ^ (-(ε / 16))) := by ring
        _ = ((6 + C_u) * C_Ψ) * (N : ℝ) ^ (-(ε / 16 - δ₁)) := by
            rw [← Real.rpow_add hNpos]; congr 2; ring
        _ ≤ δ₀ := by
            rw [Real.rpow_neg hNpos.le, ← div_eq_mul_inv,
              div_le_iff₀ (Real.rpow_pos_of_pos hNpos _)]
            linarith
    exact ⟨h1, h2, h3⟩
  have hmain := strong_step_fixed_N hW hE₀ hε hδ₁ hD hp hp_exp hp_lin hplin_exp hp_fl hpfl_exp
    hCin_pos (hΦ_nn N hN1) hΦ_le_δ₀ (hΨ_lo N (by omega) hN1) (hΨ_mono N hN1) hΨ_small_all
    hN_schur hN_sq hN_4 hN_5 (hIn N (by omega) μ hW)
  exact hmain.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hNpos.le _))

private lemma bootstrap_iter_on_grid {c₁ c₂ c₃ ϑ B E₀ η₀ ε δ₁ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hE₀ : 0 < E₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ₁ : 0 < δ₁) (hδ₁_le : 64 * δ₁ ≤ ε)
    (k : ℕ) :
    ∀ D_out : ℝ, 0 < D_out → ∃ C > 0, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∀ (μ : UpperIdx N → Measure ℂ) [∀ q, IsProbabilityMeasure (μ q)],
        WignerProdHyp N c₁ c₂ c₃ ϑ B μ →
        (Measure.pi μ).real {x |
            ∃ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
              (∃ i : Fin N, bootScale N δ₁ k (gridPt N ε E₀ η₀ a b) <
                ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
                  resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)‖) ∨
              (∃ i j : Fin N, i ≠ j ∧ bootScale N δ₁ k (gridPt N ε E₀ η₀ a b) <
                ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i j‖)} ≤
          C * (N : ℝ) ^ (-D_out) := by
  induction k with
  | zero =>
    intro D_out _
    obtain ⟨C, hC, N₀, hW⟩ := weak_local_law_on_grid (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
      (ϑ := ϑ) (B := B) (E₀ := E₀) (η₀ := η₀) (D_out := D_out) hE₀ hε hδ₁ hδ₁_le
    refine ⟨C, hC, N₀, fun N _ hN μ _ hμ ↦ ?_⟩
    simpa only [bootScale_zero] using hW N hN μ hμ
  | succ k ih =>
    intro D_out hD
    let Ψ_bd (N : ℕ) (z : ℂ) : ℝ :=
      2 * (N : ℝ) ^ (7 * δ₁ / 2) *
        (localScale N z + ((N : ℝ) * z.im)⁻¹ ^ ((1 : ℝ) - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)))
    have hΨ_lo : ∃ N_Ψ : ℕ, ∀ N : ℕ, N_Ψ ≤ N → 1 ≤ N →
        ∀ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
          (N : ℝ) ^ δ₁ * (localScale N (gridPt N ε E₀ η₀ a b) +
            Real.sqrt (bootScale N δ₁ k (gridPt N ε E₀ η₀ a b) / ((N : ℝ) * gridEta N ε η₀ b))) ≤
            Ψ_bd N (gridPt N ε E₀ η₀ a b) := by
      refine ⟨1, fun N _ hN a b ↦ ?_⟩
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
      have hηp : 0 < gridEta N ε η₀ b := gridEta_pos hN hε b
      have hzb : 0 < (gridPt N ε E₀ η₀ a b).im := by rw [gridPt_im]; exact hηp
      set z := gridPt N ε E₀ η₀ a b
      set αk : ℝ := 1 - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ k
      have hα_next : (αk + 1) / 2 = 1 - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
        dsimp only [αk]; rw [pow_succ]; ring
      have hsq_boot : Real.sqrt (bootScale N δ₁ k z / ((N : ℝ) * gridEta N ε η₀ b)) ≤
          (N : ℝ) ^ (5 * δ₁ / 2) *
            (localScale N z + ((N : ℝ) * gridEta N ε η₀ b)⁻¹ ^
              ((1 : ℝ) - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1))) := by
        rw [bootScale_def, gridPt_im, mul_div_assoc,
          Real.sqrt_mul (Real.rpow_nonneg hNpos.le _)]
        have hN_sq : Real.sqrt ((N : ℝ) ^ (5 * δ₁)) = (N : ℝ) ^ (5 * δ₁ / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; congr 1; ring
        rw [hN_sq]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hNpos.le _)
        rw [add_div]
        set u := localScale N z / ((N : ℝ) * gridEta N ε η₀ b)
        set v := ((N : ℝ) * gridEta N ε η₀ b)⁻¹ ^ αk / ((N : ℝ) * gridEta N ε η₀ b)
        have hu : 0 ≤ u := div_nonneg (localScale_pos (by omega) hzb).le (mul_pos hNpos hηp).le
        have hv : 0 ≤ v := div_nonneg (Real.rpow_nonneg (inv_nonneg.mpr (mul_pos hNpos hηp).le) _)
          (mul_pos hNpos hηp).le
        have hsq_add : Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v :=
          Real.sqrt_le_iff.mpr ⟨by positivity, by
            rw [add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
            nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v]⟩
        have hu_le : Real.sqrt u ≤ localScale N z := by
          dsimp only [u]; rw [← gridPt_im N ε E₀ η₀ a b]
          exact sqrt_localScale_div_le (N := N) (by omega) hzb
        have hv_eq : Real.sqrt v = ((N : ℝ) * gridEta N ε η₀ b)⁻¹ ^
            ((1 : ℝ) - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) := by
          dsimp only [v]
          rw [sqrt_rpow_inv_div_eq (mul_pos hNpos hηp), hα_next]
        linarith
      have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ (5 * δ₁ / 2) := Real.one_le_rpow hN1 (by linarith)
      have hloc_nn : 0 ≤ localScale N z := (localScale_pos (by omega) hzb).le
      have hrp_nn : 0 ≤ ((N : ℝ) * gridEta N ε η₀ b)⁻¹ ^
          ((1 : ℝ) - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) :=
        Real.rpow_nonneg (inv_nonneg.mpr (mul_pos hNpos hηp).le) _
      dsimp only [Ψ_bd]; rw [gridPt_im]
      calc (N : ℝ) ^ δ₁ * (localScale N z + Real.sqrt (bootScale N δ₁ k z /
            ((N : ℝ) * gridEta N ε η₀ b)))
          ≤ (N : ℝ) ^ δ₁ * ((N : ℝ) ^ (5 * δ₁ / 2) * (localScale N z +
              ((N : ℝ) * gridEta N ε η₀ b)⁻¹ ^ ((1 : ℝ) - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1))) +
              (N : ℝ) ^ (5 * δ₁ / 2) * (localScale N z +
              ((N : ℝ) * gridEta N ε η₀ b)⁻¹ ^
                ((1 : ℝ) - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)))) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ hsq_boot) (Real.rpow_nonneg hNpos.le _)
            exact (le_add_of_nonneg_right hrp_nn).trans
              (le_mul_of_one_le_left (by linarith) h1_le)
        _ = 2 * ((N : ℝ) ^ δ₁ * (N : ℝ) ^ (5 * δ₁ / 2)) *
              (localScale N z + ((N : ℝ) * gridEta N ε η₀ b)⁻¹ ^
                ((1 : ℝ) - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1))) := by ring
        _ = _ := by rw [← Real.rpow_add hNpos]; congr 3; ring
    have hΨ_dec : ∃ C_Ψ > 0, ∀ N : ℕ, 1 ≤ N →
        ∀ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
          Ψ_bd N (gridPt N ε E₀ η₀ a b) ≤ C_Ψ * (N : ℝ) ^ (-(ε / 16)) := by
      refine ⟨6, by norm_num, fun N hN a b ↦ ?_⟩
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
      have hboot := bootScale_le_decay hN hε hδ₁_le (k + 1) a b
      rw [bootScale_def] at hboot
      have h1 : (N : ℝ) ^ (7 * δ₁ / 2) ≤ (N : ℝ) ^ (5 * δ₁) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have h2 : (N : ℝ) ^ (-(ε / 8)) ≤ (N : ℝ) ^ (-(ε / 16)) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hε.1])
      have hηp : 0 < gridEta N ε η₀ b := gridEta_pos hN hε b
      have hzb : 0 < (gridPt N ε E₀ η₀ a b).im := by rw [gridPt_im]; exact hηp
      have hsum_nn : 0 ≤ localScale N (gridPt N ε E₀ η₀ a b) +
          ((N : ℝ) * (gridPt N ε E₀ η₀ a b).im)⁻¹ ^
            ((1 : ℝ) - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) :=
        add_nonneg (localScale_pos (by omega) hzb).le
          (Real.rpow_nonneg (inv_nonneg.mpr (mul_pos hNpos hzb).le) _)
      dsimp only [Ψ_bd]
      calc 2 * (N : ℝ) ^ (7 * δ₁ / 2) * _
          ≤ 2 * ((N : ℝ) ^ (5 * δ₁) * _) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hsum_nn) zero_le_two
        _ ≤ 2 * (3 * (N : ℝ) ^ (-(ε / 8))) := mul_le_mul_of_nonneg_left hboot zero_le_two
        _ ≤ 6 * (N : ℝ) ^ (-(ε / 16)) := by linarith
    have hΨ_mono : ∀ N : ℕ, 1 ≤ N → ∀ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀)),
        Ψ_bd N (gridPt N ε E₀ η₀ a b.castSucc) ≤ Ψ_bd N (gridPt N ε E₀ η₀ a b.succ) := by
      intro N hN a b
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
      have hanti := bootScale_antitone_im hN δ₁ (k + 1) (gridE N E₀ a)
        (gridEta_pos hN hε b.succ) (gridEta_antitone hN hε b)
      rw [bootScale_def, bootScale_def] at hanti
      have hle := le_of_mul_le_mul_left hanti (Real.rpow_pos_of_pos hNpos (5 * δ₁))
      exact mul_le_mul_of_nonneg_left hle (by positivity)
    obtain ⟨C, hC, N_st, hStep⟩ := strong_bootstrap_step hc₁ hc₁₂ hc₃ hE₀ hε hδ₁ hδ₁_le hD
      (fun N hN z hz ↦ (bootScale_pos (by omega) δ₁ k hz).le)
      ⟨3, by norm_num, fun N hN a b ↦ bootScale_le_decay hN hε hδ₁_le k a b⟩
      hΨ_lo hΨ_dec hΨ_mono ih
    obtain ⟨N_12, hN_12⟩ := exists_nat_rpow_ge (γ := δ₁ / 2) (by linarith) 12
    refine ⟨C, hC, max N_st N_12, fun N _ hN μ _ hμ ↦ ?_⟩
    refine (measureReal_mono ?_).trans (hStep N (le_trans (le_max_left _ _) hN) μ hμ)
    intro x hx
    rcases hx with ⟨a, b, ⟨i, hdiag_gt⟩ | ⟨i, j, hij, hoff_gt⟩⟩
    · refine ⟨a, b, fun hgood ↦ ?_⟩
      rcases hgood with ⟨_, hU, _, _, hfive⟩
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
      have h12 : (12 : ℝ) ≤ (N : ℝ) ^ (δ₁ / 2) := hN_12 N (le_trans (le_max_right _ _) hN)
      have hzb : 0 < (gridPt N ε E₀ η₀ a b).im := by
        rw [gridPt_im]; exact gridEta_pos NeZero.one_le hε b
      have hΨ_pos : 0 < Ψ_bd N (gridPt N ε E₀ η₀ a b) := by
        dsimp only [Ψ_bd]
        have hloc := localScale_pos (NeZero.pos N) hzb
        have hrp : 0 ≤ ((N : ℝ) * (gridPt N ε E₀ η₀ a b).im)⁻¹ ^
            ((1 : ℝ) - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) :=
          Real.rpow_nonneg (inv_nonneg.mpr (mul_pos hNpos hzb).le) _
        exact mul_pos (by positivity) (by linarith)
      have hsq : Real.sqrt ((N : ℝ) ^ (2 * δ₁) * (Ψ_bd N (gridPt N ε E₀ η₀ a b)) ^ 2) =
          (N : ℝ) ^ δ₁ * Ψ_bd N (gridPt N ε E₀ η₀ a b) := by
        rw [Real.sqrt_mul (Real.rpow_nonneg hNpos.le _), Real.sqrt_sq hΨ_pos.le,
          Real.sqrt_eq_rpow, ← Real.rpow_mul hNpos.le]; congr 2; ring
      rw [hsq] at hfive
      have htri := norm_add_le
        ((hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
          (N : ℂ)⁻¹ * ∑ k' : Fin N, (hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ k' k')
        ((N : ℂ)⁻¹ * ∑ k' : Fin N, (hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ k' k' -
          resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b))
      simp only [sub_add_sub_cancel] at htri
      have h6 : 6 * ((N : ℝ) ^ δ₁ * Ψ_bd N (gridPt N ε E₀ η₀ a b)) ≤
          bootScale N δ₁ (k + 1) (gridPt N ε E₀ η₀ a b) := by
        rw [bootScale_def]; dsimp only [Ψ_bd]
        have hsum_nn : 0 ≤ localScale N (gridPt N ε E₀ η₀ a b) +
            ((N : ℝ) * (gridPt N ε E₀ η₀ a b).im)⁻¹ ^
              ((1 : ℝ) - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) := by
          have := localScale_pos (NeZero.pos N) hzb
          have : 0 ≤ ((N : ℝ) * (gridPt N ε E₀ η₀ a b).im)⁻¹ ^
              ((1 : ℝ) - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) :=
            Real.rpow_nonneg (inv_nonneg.mpr (mul_pos hNpos hzb).le) _
          linarith
        calc 6 * ((N : ℝ) ^ δ₁ * (2 * (N : ℝ) ^ (7 * δ₁ / 2) * _))
            = 12 * ((N : ℝ) ^ δ₁ * (N : ℝ) ^ (7 * δ₁ / 2)) * _ := by ring
          _ ≤ (N : ℝ) ^ (δ₁ / 2) * ((N : ℝ) ^ δ₁ * (N : ℝ) ^ (7 * δ₁ / 2)) * _ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 (by positivity)) hsum_nn
          _ = (N : ℝ) ^ (5 * δ₁) * _ := by
              rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 2; ring
      have := hU i
      linarith
    · refine ⟨a, b, fun hgood ↦ ?_⟩
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
      have h12 : (12 : ℝ) ≤ (N : ℝ) ^ (δ₁ / 2) := hN_12 N (le_trans (le_max_right _ _) hN)
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr NeZero.one_le
      have hzb : 0 < (gridPt N ε E₀ η₀ a b).im := by
        rw [gridPt_im]; exact gridEta_pos NeZero.one_le hε b
      have hsum_nn : 0 ≤ localScale N (gridPt N ε E₀ η₀ a b) +
          ((N : ℝ) * (gridPt N ε E₀ η₀ a b).im)⁻¹ ^
            ((1 : ℝ) - (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)) :=
        add_nonneg (localScale_pos (NeZero.pos N) hzb).le
          (Real.rpow_nonneg (inv_nonneg.mpr (mul_pos hNpos hzb).le) _)
      have hle : Ψ_bd N (gridPt N ε E₀ η₀ a b) ≤
          bootScale N δ₁ (k + 1) (gridPt N ε E₀ η₀ a b) := by
        rw [bootScale_def]; dsimp only [Ψ_bd]
        have h2 : (2 : ℝ) * (N : ℝ) ^ (7 * δ₁ / 2) ≤ (N : ℝ) ^ (5 * δ₁) := by
          have h1 : (2 : ℝ) ≤ (N : ℝ) ^ (δ₁ / 2) := by linarith
          calc 2 * (N : ℝ) ^ (7 * δ₁ / 2) ≤ (N : ℝ) ^ (δ₁ / 2) * (N : ℝ) ^ (7 * δ₁ / 2) :=
                mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le _)
            _ = (N : ℝ) ^ (4 * δ₁) := by rw [← Real.rpow_add hNpos]; congr 1; ring
            _ ≤ (N : ℝ) ^ (5 * δ₁) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        exact mul_le_mul_of_nonneg_right h2 hsum_nn
      exact not_lt_of_ge ((hgood.1 i j hij).trans hle) hoff_gt

/-- **Optimal Strong Local Semicircle Law on the Spectral Lattice**: uniform averaged bound
`N ^ (δ / 2) / (N * Im z)` and entrywise bound `N ^ (δ / 2) * localScale N z` across the entire
spectral lattice `gridPt` with failure probability `≤ C * N ^ (-D_out)` for all `N ≥ N₀`. -/
theorem strong_local_law_on_grid {c₁ c₂ c₃ ϑ B E₀ η₀ ε δ D_out : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hE₀ : 0 < E₀) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hD : 0 < D_out) :
    ∃ C > 0, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
      ∀ (μ : UpperIdx N → Measure ℂ) [∀ q, IsProbabilityMeasure (μ q)],
        WignerProdHyp N c₁ c₂ c₃ ϑ B μ →
        (Measure.pi μ).real {x |
            ∃ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
              (N : ℝ) ^ (δ / 2) / ((N : ℝ) * gridEta N ε η₀ b) <
                ‖(N : ℂ)⁻¹ * ∑ i : Fin N,
                    (hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
                  resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)‖ ∨
              (∃ i j : Fin N, (N : ℝ) ^ (δ / 2) * localScale N (gridPt N ε E₀ η₀ a b) <
                ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i j -
                  (if i = j then
                    resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)
                  else 0)‖)} ≤
          C * (N : ℝ) ^ (-D_out) := by
  set δ₁ : ℝ := min (δ / 64) (ε / 64)
  have hδ₁ : 0 < δ₁ := lt_min (by positivity) (by linarith [hε.1])
  have hδ₁_ε : 64 * δ₁ ≤ ε := by linarith [min_le_right (δ / 64) (ε / 64)]
  have hδ₁_δ : 64 * δ₁ ≤ δ := by linarith [min_le_left (δ / 64) (ε / 64)]
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < δ₁ / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hγ : (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ K ≤ δ₁ / 2 := by
    have : 0 ≤ (1 / 2 : ℝ) ^ K := by positivity
    linarith
  let Ψ_opt (N : ℕ) (z : ℂ) : ℝ := (N : ℝ) ^ (5 * δ₁) * localScale N z
  have hΨ_lo : ∃ N_Ψ : ℕ, ∀ N : ℕ, N_Ψ ≤ N → 1 ≤ N →
      ∀ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
        (N : ℝ) ^ δ₁ * (localScale N (gridPt N ε E₀ η₀ a b) +
          Real.sqrt (bootScale N δ₁ K (gridPt N ε E₀ η₀ a b) / ((N : ℝ) * gridEta N ε η₀ b))) ≤
          Ψ_opt N (gridPt N ε E₀ η₀ a b) := by
    obtain ⟨N_a, hNa⟩ := exists_nat_rpow_ge (γ := 1) one_pos (max η₀ 4)
    obtain ⟨N_b, hNb⟩ := exists_nat_rpow_ge (γ := δ₁) hδ₁ (1 + Real.sqrt 2)
    refine ⟨max N_a N_b, fun N hN hN1 a b ↦ ?_⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hN_cast1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
    have hηp : 0 < gridEta N ε η₀ b := gridEta_pos hN1 hε b
    have hzb : 0 < (gridPt N ε E₀ η₀ a b).im := by rw [gridPt_im]; exact hηp
    set z := gridPt N ε E₀ η₀ a b
    have hNη_le : (N : ℝ) * gridEta N ε η₀ b ≤ (N : ℝ) ^ 2 := by
      have h1 : max η₀ 4 ≤ (N : ℝ) := by
        simpa [Real.rpow_one] using hNa N (le_trans (le_max_left _ _) hN)
      have h2 := (gridEta_bounds hN1 hε b).2
      nlinarith
    set γ : ℝ := (3 / 4 : ℝ) * (1 / 2 : ℝ) ^ K
    have hγ_nn : 0 ≤ γ := by dsimp only [γ]; positivity
    have hboot_le : bootScale N δ₁ K z ≤ 2 * (N : ℝ) ^ (6 * δ₁) * localScale N z := by
      rw [bootScale_def, gridPt_im]
      have hrp : ((N : ℝ) * gridEta N ε η₀ b)⁻¹ ^ ((1 : ℝ) - γ) ≤
          (N : ℝ) ^ δ₁ * ((N : ℝ) * gridEta N ε η₀ b)⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add (inv_pos.mpr (mul_pos hNpos hηp)), Real.rpow_one,
          Real.rpow_neg (inv_nonneg.mpr (mul_pos hNpos hηp).le),
          Real.inv_rpow (mul_pos hNpos hηp).le, inv_inv, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (mul_pos hNpos hηp).le)
        calc ((N : ℝ) * gridEta N ε η₀ b) ^ γ
            ≤ ((N : ℝ) ^ 2) ^ γ := Real.rpow_le_rpow (mul_pos hNpos hηp).le hNη_le hγ_nn
          _ = (N : ℝ) ^ (2 * γ) := by
              rw [← Real.rpow_two, ← Real.rpow_mul hNpos.le]
          _ ≤ (N : ℝ) ^ δ₁ := Real.rpow_le_rpow_of_exponent_le hN_cast1 (by linarith)
      have hinv_loc : ((N : ℝ) * gridEta N ε η₀ b)⁻¹ ≤ localScale N z := by
        rw [localScale_def, gridPt_im]
        linarith [Real.sqrt_nonneg ((resolventTransform (semicircleReal 0 1) z).im /
          ((N : ℝ) * gridEta N ε η₀ b))]
      have h1_le : (1 : ℝ) ≤ (N : ℝ) ^ δ₁ := Real.one_le_rpow hN_cast1 hδ₁.le
      have hloc_nn : 0 ≤ localScale N z := (localScale_pos (by omega) hzb).le
      calc (N : ℝ) ^ (5 * δ₁) * (localScale N z +
            ((N : ℝ) * gridEta N ε η₀ b)⁻¹ ^ ((1 : ℝ) - γ))
          ≤ (N : ℝ) ^ (5 * δ₁) * ((N : ℝ) ^ δ₁ * localScale N z +
              (N : ℝ) ^ δ₁ * localScale N z) := by
            refine mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_left hloc_nn h1_le)
              (hrp.trans (mul_le_mul_of_nonneg_left hinv_loc (Real.rpow_nonneg hNpos.le _))))
              (Real.rpow_nonneg hNpos.le _)
        _ = 2 * ((N : ℝ) ^ (5 * δ₁) * (N : ℝ) ^ δ₁) * localScale N z := by ring
        _ = 2 * (N : ℝ) ^ (6 * δ₁) * localScale N z := by
            rw [← Real.rpow_add hNpos]; congr 3; ring
    have hsq : Real.sqrt (bootScale N δ₁ K z / ((N : ℝ) * gridEta N ε η₀ b)) ≤
        Real.sqrt 2 * (N : ℝ) ^ (3 * δ₁) * localScale N z := by
      have h1 : bootScale N δ₁ K z / ((N : ℝ) * gridEta N ε η₀ b) ≤
          (2 * (N : ℝ) ^ (6 * δ₁)) * (localScale N z / ((N : ℝ) * gridEta N ε η₀ b)) := by
        rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hboot_le (mul_pos hNpos hηp).le
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two,
        Real.sqrt_eq_rpow ((N : ℝ) ^ (6 * δ₁)), ← Real.rpow_mul hNpos.le] at h2
      have hexp : 6 * δ₁ * (1 / 2 : ℝ) = 3 * δ₁ := by ring
      rw [hexp] at h2
      have hloc_sq :
          Real.sqrt (localScale N z / ((N : ℝ) * gridEta N ε η₀ b)) ≤ localScale N z := by
        rw [← gridPt_im N ε E₀ η₀ a b]
        exact sqrt_localScale_div_le (N := N) (by omega) hzb
      exact h2.trans (mul_le_mul_of_nonneg_left hloc_sq (by positivity))
    have h1_le3 : (1 : ℝ) ≤ (N : ℝ) ^ (3 * δ₁) := Real.one_le_rpow hN_cast1 (by linarith)
    have hloc_nn : 0 ≤ localScale N z := (localScale_pos (by omega) hzb).le
    have hsqrt2_N : 1 + Real.sqrt 2 ≤ (N : ℝ) ^ δ₁ := hNb N (le_trans (le_max_right _ _) hN)
    dsimp only [Ψ_opt]
    calc (N : ℝ) ^ δ₁ * (localScale N z + Real.sqrt (bootScale N δ₁ K z /
          ((N : ℝ) * gridEta N ε η₀ b)))
        ≤ (N : ℝ) ^ δ₁ * ((1 + Real.sqrt 2) * (N : ℝ) ^ (3 * δ₁) * localScale N z) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hNpos.le _)
          have := le_mul_of_one_le_left hloc_nn h1_le3
          linarith
      _ = (1 + Real.sqrt 2) * ((N : ℝ) ^ δ₁ * (N : ℝ) ^ (3 * δ₁)) * localScale N z := by ring
      _ ≤ (N : ℝ) ^ δ₁ * ((N : ℝ) ^ δ₁ * (N : ℝ) ^ (3 * δ₁)) * localScale N z :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hsqrt2_N (by positivity)) hloc_nn
      _ = (N : ℝ) ^ (5 * δ₁) * localScale N z := by
          rw [← Real.rpow_add hNpos, ← Real.rpow_add hNpos]; congr 2; ring
  have hΨ_dec : ∃ C_Ψ > 0, ∀ N : ℕ, 1 ≤ N →
      ∀ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀ + 1)),
        Ψ_opt N (gridPt N ε E₀ η₀ a b) ≤ C_Ψ * (N : ℝ) ^ (-(ε / 16)) := by
    refine ⟨3, by norm_num, fun N hN a b ↦ ?_⟩
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hzb : 0 < (gridPt N ε E₀ η₀ a b).im := by rw [gridPt_im]; exact gridEta_pos hN hε b
    have h1 : Ψ_opt N (gridPt N ε E₀ η₀ a b) ≤ bootScale N δ₁ 0 (gridPt N ε E₀ η₀ a b) := by
      dsimp only [Ψ_opt]; rw [bootScale_def]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (Real.rpow_nonneg (inv_nonneg.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) hzb).le) _))
        (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    exact h1.trans ((bootScale_le_decay hN hε hδ₁_ε 0 a b).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hε.1]))
        (by norm_num)))
  have hΨ_mono : ∀ N : ℕ, 1 ≤ N → ∀ (a : Fin (gridKE N E₀ + 1)) (b : Fin (gridKEta N η₀)),
      Ψ_opt N (gridPt N ε E₀ η₀ a b.castSucc) ≤ Ψ_opt N (gridPt N ε E₀ η₀ a b.succ) := by
    intro N hN a b
    exact mul_le_mul_of_nonneg_left (localScale_antitone_im N (gridE N E₀ a)
      (gridEta_pos hN hε b.succ) (gridEta_antitone hN hε b))
      (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  obtain ⟨C, hC, N_st, hStep⟩ := strong_bootstrap_step hc₁ hc₁₂ hc₃ hE₀ hε hδ₁ hδ₁_ε hD
    (fun N hN z hz ↦ (bootScale_pos (by omega) δ₁ K hz).le)
    ⟨3, by norm_num, fun N hN a b ↦ bootScale_le_decay hN hε hδ₁_ε K a b⟩
    hΨ_lo hΨ_dec hΨ_mono (bootstrap_iter_on_grid hc₁ hc₁₂ hc₃ hE₀ hε hδ₁ hδ₁_ε K)
  obtain ⟨N_21, hN_21⟩ := exists_nat_rpow_ge (γ := δ / 4) (by positivity) 21
  refine ⟨C, hC, max N_st N_21, fun N _ hN μ _ hμ ↦ ?_⟩
  refine (measureReal_mono ?_).trans (hStep N (le_trans (le_max_left _ _) hN) μ hμ)
  intro x hx
  rcases hx with ⟨a, b, havg_gt | ⟨i, j, hij_gt⟩⟩
  · refine ⟨a, b, fun hgood ↦ ?_⟩
    rcases hgood with ⟨_, _, hbig, hsm, _⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr NeZero.one_le
    have hηp : 0 < gridEta N ε η₀ b := gridEta_pos NeZero.one_le hε b
    have hzb : 0 < (gridPt N ε E₀ η₀ a b).im := by rw [gridPt_im]; exact hηp
    have hr_eq : (N : ℝ) ^ (2 * δ₁) * (Ψ_opt N (gridPt N ε E₀ η₀ a b)) ^ 2 =
        (N : ℝ) ^ (12 * δ₁) * localScale N (gridPt N ε E₀ η₀ a b) ^ 2 := by
      dsimp only [Ψ_opt]
      rw [mul_pow, ← mul_assoc, ← Real.rpow_two ((N : ℝ) ^ (5 * δ₁)),
        ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
      congr 2; ring
    rw [hr_eq] at hbig hsm
    have havg_bd := averaged_bound_of_dichotomy (NeZero.pos N) hzb
      (Real.one_le_rpow hN1 (by linarith)) hbig hsm
    rw [gridPt_im] at havg_bd
    have h20 : 20 * (N : ℝ) ^ (12 * δ₁) ≤ (N : ℝ) ^ (δ / 2) := by
      have h1 : (20 : ℝ) ≤ (N : ℝ) ^ (δ / 4) := by
        linarith [hN_21 N (le_trans (le_max_right _ _) hN)]
      calc 20 * (N : ℝ) ^ (12 * δ₁) ≤ (N : ℝ) ^ (δ / 4) * (N : ℝ) ^ (12 * δ₁) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le _)
        _ = (N : ℝ) ^ (δ / 4 + 12 * δ₁) := (Real.rpow_add hNpos _ _).symm
        _ ≤ (N : ℝ) ^ (δ / 2) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hle := havg_bd.trans (div_le_div_of_nonneg_right h20 (mul_pos hNpos hηp).le)
    exact not_lt_of_ge hle havg_gt
  · refine ⟨a, b, fun hgood ↦ ?_⟩
    rcases hgood with ⟨hoff, hU, hbig, hsm, _⟩
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr NeZero.one_le
    have hηp : 0 < gridEta N ε η₀ b := gridEta_pos NeZero.one_le hε b
    have hzb : 0 < (gridPt N ε E₀ η₀ a b).im := by rw [gridPt_im]; exact hηp
    have hloc_pos : 0 < localScale N (gridPt N ε E₀ η₀ a b) := localScale_pos (NeZero.pos N) hzb
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte] at hij_gt
      have hr_eq : (N : ℝ) ^ (2 * δ₁) * (Ψ_opt N (gridPt N ε E₀ η₀ a b)) ^ 2 =
          (N : ℝ) ^ (12 * δ₁) * localScale N (gridPt N ε E₀ η₀ a b) ^ 2 := by
        dsimp only [Ψ_opt]
        rw [mul_pow, ← mul_assoc, ← Real.rpow_two ((N : ℝ) ^ (5 * δ₁)),
          ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
        congr 2; ring
      rw [hr_eq] at hbig hsm
      have havg_bd := averaged_bound_of_dichotomy (NeZero.pos N) hzb
        (Real.one_le_rpow hN1 (by linarith)) hbig hsm
      have hinv_loc : ((N : ℝ) * (gridPt N ε E₀ η₀ a b).im)⁻¹ ≤
          localScale N (gridPt N ε E₀ η₀ a b) := by
        rw [localScale_def]
        linarith [Real.sqrt_nonneg
          ((resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)).im /
            ((N : ℝ) * (gridPt N ε E₀ η₀ a b).im))]
      have havg_loc : 20 * (N : ℝ) ^ (12 * δ₁) / ((N : ℝ) * (gridPt N ε E₀ η₀ a b).im) ≤
          20 * (N : ℝ) ^ (12 * δ₁) * localScale N (gridPt N ε E₀ η₀ a b) := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv_loc (by positivity)
      have hUi : ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
          (N : ℂ)⁻¹ * ∑ k' : Fin N, (hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ k' k'‖ ≤
          (N : ℝ) ^ (6 * δ₁) * localScale N (gridPt N ε E₀ η₀ a b) := by
        refine (hU i).trans_eq ?_
        dsimp only [Ψ_opt]; rw [← mul_assoc, ← Real.rpow_add hNpos]; congr 2; ring
      have htri := norm_add_le
        ((hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
          (N : ℂ)⁻¹ * ∑ k' : Fin N, (hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ k' k')
        ((N : ℂ)⁻¹ * ∑ k' : Fin N, (hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ k' k' -
          resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b))
      simp only [sub_add_sub_cancel] at htri
      have h21 : (N : ℝ) ^ (6 * δ₁) + 20 * (N : ℝ) ^ (12 * δ₁) ≤ (N : ℝ) ^ (δ / 2) := by
        have h6_12 : (N : ℝ) ^ (6 * δ₁) ≤ (N : ℝ) ^ (12 * δ₁) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
        have h1 : (21 : ℝ) ≤ (N : ℝ) ^ (δ / 4) := hN_21 N (le_trans (le_max_right _ _) hN)
        calc (N : ℝ) ^ (6 * δ₁) + 20 * (N : ℝ) ^ (12 * δ₁)
            ≤ 21 * (N : ℝ) ^ (12 * δ₁) := by linarith
          _ ≤ (N : ℝ) ^ (δ / 4) * (N : ℝ) ^ (12 * δ₁) :=
              mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le _)
          _ = (N : ℝ) ^ (δ / 4 + 12 * δ₁) := (Real.rpow_add hNpos _ _).symm
          _ ≤ (N : ℝ) ^ (δ / 2) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hle : ‖(hermOfUpper x - gridPt N ε E₀ η₀ a b • 1)⁻¹ i i -
          resolventTransform (semicircleReal 0 1) (gridPt N ε E₀ η₀ a b)‖ ≤
          (N : ℝ) ^ (δ / 2) * localScale N (gridPt N ε E₀ η₀ a b) := by
        calc _ ≤ ((N : ℝ) ^ (6 * δ₁) + 20 * (N : ℝ) ^ (12 * δ₁)) *
              localScale N (gridPt N ε E₀ η₀ a b) := by linarith
          _ ≤ (N : ℝ) ^ (δ / 2) * localScale N (gridPt N ε E₀ η₀ a b) :=
              mul_le_mul_of_nonneg_right h21 hloc_pos.le
      exact not_lt_of_ge hle hij_gt
    · simp only [hij, ↓reduceIte, sub_zero] at hij_gt
      have h5 : (N : ℝ) ^ (5 * δ₁) ≤ (N : ℝ) ^ (δ / 2) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have hle := (hoff i j hij).trans (mul_le_mul_of_nonneg_right h5 hloc_pos.le)
      exact not_lt_of_ge hle hij_gt

end LatticeBootstrap

end ProbabilityTheory
end
