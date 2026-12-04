module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Elliptic and Multi-Time One-Sided Parabolic Semijets

Second-order elliptic semijets `J^{2,+}_Ω u(x₀)`, `J^{2,-}_Ω u(x₀)` and their closures
`J̄^{2,+}_Ω u(x₀)`, `J̄^{2,-}_Ω u(x₀)`, multi-time one-sided parabolic semijets
`𝒫^{2,+}_{Ω × S} u(x₀, t₀)`, `𝒫^{2,-}_{Ω × S} u(x₀, t₀)` and their closures, single-time
specializations on `Ω × I`, and their fundamental properties: symmetry of the second-order matrix,
sign duality, domain monotonicity, spatial and one-sided temporal locality, inclusion in and
diagonal-sequence closedness of closures, exact `Fin 1` equivalence, spatial slice restriction, and
nontrivial positive and negative witnesses.

## Main declarations

* `TauCeti.PDE.ellipticSuperjet`, `TauCeti.PDE.ellipticSubjet`,
  `TauCeti.PDE.ellipticSuperjetClosure`, `TauCeti.PDE.ellipticSubjetClosure`: second-order
  elliptic semijets and their closures on `EuclideanSpace ℝ ι`.
* `TauCeti.PDE.parabolicSuperjet`, `TauCeti.PDE.parabolicSubjet`,
  `TauCeti.PDE.parabolicSuperjetClosure`, `TauCeti.PDE.parabolicSubjetClosure`: multi-time
  one-sided parabolic semijets and their closures.
* `TauCeti.PDE.parabolicSuperjet1`, `TauCeti.PDE.parabolicSubjet1`,
  `TauCeti.PDE.parabolicSuperjet1Closure`, `TauCeti.PDE.parabolicSubjet1Closure`: single-time
  one-sided parabolic semijets and their closures, with exact equivalences to `κ = Fin 1`.
* `TauCeti.PDE.mem_ellipticSubjet_iff_neg`, `TauCeti.PDE.mem_parabolicSubjet_iff_neg`,
  `TauCeti.PDE.mem_parabolicSubjet1_iff_neg`: sign duality between subjets and superjets (and
  their closures).
* `TauCeti.PDE.ellipticSuperjet_mono`, `TauCeti.PDE.parabolicSuperjet_mono`,
  `TauCeti.PDE.parabolicSuperjet1_mono`, `TauCeti.PDE.ellipticSuperjet_congr_nhds`,
  `TauCeti.PDE.parabolicSuperjet_congr_nhds`, `TauCeti.PDE.parabolicSuperjet1_congr_nhds`: domain
  monotonicity and neighborhood locality.
* `TauCeti.PDE.mem_ellipticSuperjetClosure_of_tendsto`,
  `TauCeti.PDE.mem_parabolicSuperjetClosure_of_tendsto`,
  `TauCeti.PDE.mem_parabolicSuperjet1Closure_of_tendsto`: diagonal-sequence closedness of closures.
* `TauCeti.PDE.mem_ellipticSuperjet_of_mem_parabolicSuperjet`: spatial slice restriction from
  multi-time parabolic semijets to elliptic semijets.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Matrix Metric Set
open scoped RealInnerProductSpace Topology

/-! ### Matrix symmetry and diagonal-limit helpers -/

private lemma isSymm_neg_iff {ι : Type*} {X : Matrix ι ι ℝ} : (-X).IsSymm ↔ X.IsSymm :=
  ⟨fun h ↦ by simpa [Matrix.IsSymm] using congrArg Neg.neg h,
    fun h ↦ by simpa [Matrix.IsSymm] using congrArg Neg.neg h⟩

private lemma isSymm_of_tendsto {ι : Type*} {X : ℕ → Matrix ι ι ℝ} {X₀ : Matrix ι ι ℝ}
    (hX : ∀ n, (X n).IsSymm) (hlim : Tendsto X atTop (𝓝 X₀)) : X₀.IsSymm := by
  ext i j
  have hpi : Tendsto (fun n (r c : ι) ↦ X n r c) atTop (𝓝 fun r c ↦ X₀ r c) := hlim
  have hij : Tendsto (fun n ↦ X n j i) atTop (𝓝 (X₀ j i)) :=
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hpi) j)) i
  have hji : Tendsto (fun n ↦ X n i j) atTop (𝓝 (X₀ i j)) :=
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hpi) i)) j
  have heq : (fun n ↦ X n j i) = (fun n ↦ X n i j) := by
    funext n
    simpa [Matrix.transpose_apply] using congrFun (congrFun (hX n) i) j
  rw [Matrix.transpose_apply]
  exact tendsto_nhds_unique hij (heq ▸ hji)

private lemma tendsto_matrix_iff {ι : Type*} [Finite ι]
    {X : ℕ → Matrix ι ι ℝ} {X₀ : Matrix ι ι ℝ} :
    Tendsto X atTop (𝓝 X₀) ↔
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ i j, |X n i j - X₀ i j| < ε := by
  constructor
  · intro h ε hε
    have hpi : Tendsto (fun n (r c : ι) ↦ X n r c) atTop (𝓝 fun r c ↦ X₀ r c) := h
    have hpair : ∀ p : ι × ι, ∀ᶠ n in atTop, |X n p.1 p.2 - X₀ p.1 p.2| < ε := fun p ↦ by
      have hp := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hpi) p.1)) p.2
      exact (Metric.tendsto_nhds.mp hp ε hε).mono fun n hn ↦ by simpa [Real.dist_eq] using hn
    exact (Filter.eventually_all.mpr hpair).mono fun n hn i j ↦ hn (i, j)
  · intro h
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
      Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    exact (h ε hε).mono fun n hn ↦ by simpa [Real.dist_eq] using hn i j

private lemma eventually_inv_add_one_lt {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ((k : ℝ) + 1)⁻¹ < ε := by
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact (Metric.tendsto_nhds.mp hinv ε hε).mono fun k hk ↦ by
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    simpa [Real.dist_eq, abs_of_pos hpos] using hk

private lemma tendsto_of_dist_lt_inv {α : Type*} [PseudoMetricSpace α]
    {y x : ℕ → α} {x₀ : α} (hx : Tendsto x atTop (𝓝 x₀))
    (hdist : ∀ k, dist (y k) (x k) < ((k : ℝ) + 1)⁻¹) :
    Tendsto y atTop (𝓝 x₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  exact ((Metric.tendsto_nhds.mp hx _ (half_pos hε)).and
    (eventually_inv_add_one_lt (half_pos hε))).mono fun k ⟨hk1, hk2⟩ ↦ by
      calc dist (y k) x₀ ≤ dist (y k) (x k) + dist (x k) x₀ := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add ((hdist k).trans hk2) hk1
        _ = ε := add_halves ε

private lemma tendsto_matrix_of_abs_sub_lt_inv {ι : Type*} [Finite ι]
    {Y XSeq : ℕ → Matrix ι ι ℝ} {X : Matrix ι ι ℝ}
    (hX : Tendsto XSeq atTop (𝓝 X))
    (hdist : ∀ k i j, |Y k i j - XSeq k i j| < ((k : ℝ) + 1)⁻¹) :
    Tendsto Y atTop (𝓝 X) := by
  rw [tendsto_matrix_iff]
  intro ε hε
  exact ((tendsto_matrix_iff.mp hX (ε / 2) (half_pos hε)).and
    (eventually_inv_add_one_lt (half_pos hε))).mono fun k ⟨hk1, hk2⟩ i j ↦ by
      calc |Y k i j - X i j|
          = |(Y k i j - XSeq k i j) + (XSeq k i j - X i j)| := by ring_nf
        _ ≤ |Y k i j - XSeq k i j| + |XSeq k i j - X i j| := abs_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add ((hdist k i j).trans hk2) (hk1 i j)
        _ = ε := add_halves ε

/-! ### Elliptic second-order semijets and closures -/

section EllipticSemijet

variable {ι : Type*} [Fintype ι]

/-- Second-order elliptic superjet `J^{2,+}_Ω u(x₀)` of `u : EuclideanSpace ℝ ι → ℝ` on `Ω` at
`x₀`: pairs `(p, X)` with symmetric `X` such that
`u x ≤ u x₀ + ⟪p, x - x₀⟫ + ½ (x - x₀)ᵀ X (x - x₀) + o(‖x - x₀‖²)` as `x → x₀` in `Ω`. -/
def ellipticSuperjet (Ω : Set (EuclideanSpace ℝ ι)) (u : EuclideanSpace ℝ ι → ℝ)
    (x₀ : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {pX | pX.2.IsSymm ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, ‖x - x₀‖ < δ →
      u x ≤ u x₀ + ⟪pX.1, x - x₀⟫ +
        (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (pX.2 *ᵥ (x - x₀).ofLp)) + ε * ‖x - x₀‖ ^ 2}

/-- Definitional unfolding of `TauCeti.PDE.ellipticSuperjet`. -/
theorem ellipticSuperjet_def (Ω : Set (EuclideanSpace ℝ ι)) (u : EuclideanSpace ℝ ι → ℝ)
    (x₀ : EuclideanSpace ℝ ι) :
    ellipticSuperjet Ω u x₀ =
      {pX | pX.2.IsSymm ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, ‖x - x₀‖ < δ →
          u x ≤ u x₀ + ⟪pX.1, x - x₀⟫ +
            (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (pX.2 *ᵥ (x - x₀).ofLp)) + ε * ‖x - x₀‖ ^ 2} := by
  rw [ellipticSuperjet]

theorem mem_ellipticSuperjet_iff {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ}
    {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSuperjet Ω u x₀ ↔
      X.IsSymm ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, ‖x - x₀‖ < δ →
          u x ≤ u x₀ + ⟪p, x - x₀⟫ +
            (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (X *ᵥ (x - x₀).ofLp)) + ε * ‖x - x₀‖ ^ 2 := by
  rw [ellipticSuperjet_def]; rfl

/-- The second-order matrix of an elliptic superjet element is symmetric. -/
theorem isSymm_of_mem_ellipticSuperjet {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ}
    {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    (h : (p, X) ∈ ellipticSuperjet Ω u x₀) : X.IsSymm :=
  (mem_ellipticSuperjet_iff.mp h).1

/-- Second-order elliptic subjet `J^{2,-}_Ω u(x₀) = -J^{2,+}_Ω (-u)(x₀)`. -/
def ellipticSubjet (Ω : Set (EuclideanSpace ℝ ι)) (u : EuclideanSpace ℝ ι → ℝ)
    (x₀ : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {pX | (-pX.1, -pX.2) ∈ ellipticSuperjet Ω (-u) x₀}

/-- Definitional unfolding of `TauCeti.PDE.ellipticSubjet`. -/
theorem ellipticSubjet_def (Ω : Set (EuclideanSpace ℝ ι)) (u : EuclideanSpace ℝ ι → ℝ)
    (x₀ : EuclideanSpace ℝ ι) :
    ellipticSubjet Ω u x₀ = {pX | (-pX.1, -pX.2) ∈ ellipticSuperjet Ω (-u) x₀} := by
  rw [ellipticSubjet]

/-- Duality between elliptic subjets and superjets: `(p, X) ∈ J^{2,-}_Ω u(x₀)` if and only if
`(-p, -X) ∈ J^{2,+}_Ω (-u)(x₀)`. -/
theorem mem_ellipticSubjet_iff_neg {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ}
    {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSubjet Ω u x₀ ↔ (-p, -X) ∈ ellipticSuperjet Ω (-u) x₀ := by
  rw [ellipticSubjet_def]; rfl

theorem mem_ellipticSubjet_iff {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ}
    {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSubjet Ω u x₀ ↔
      X.IsSymm ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, ‖x - x₀‖ < δ →
          u x₀ + ⟪p, x - x₀⟫ +
            (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (X *ᵥ (x - x₀).ofLp)) - ε * ‖x - x₀‖ ^ 2 ≤ u x := by
  rw [mem_ellipticSubjet_iff_neg, mem_ellipticSuperjet_iff]
  refine and_congr isSymm_neg_iff <| forall₂_congr fun ε _ ↦ exists_congr fun δ ↦
    and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ imp_congr_right fun _ ↦ ?_
  simp only [Pi.neg_apply, inner_neg_left, Matrix.neg_mulVec, dotProduct_neg]
  constructor <;> intro h <;> linarith

/-- The second-order matrix of an elliptic subjet element is symmetric. -/
theorem isSymm_of_mem_ellipticSubjet {Ω : Set (EuclideanSpace ℝ ι)} {u : EuclideanSpace ℝ ι → ℝ}
    {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    (h : (p, X) ∈ ellipticSubjet Ω u x₀) : X.IsSymm :=
  (mem_ellipticSubjet_iff.mp h).1

/-- Closure `J̄^{2,+}_Ω u(x₀)` of the elliptic superjet. -/
def ellipticSuperjetClosure (Ω : Set (EuclideanSpace ℝ ι)) (u : EuclideanSpace ℝ ι → ℝ)
    (x₀ : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {pX | pX.2.IsSymm ∧
    ∃ (x : ℕ → EuclideanSpace ℝ ι) (p : ℕ → EuclideanSpace ℝ ι) (X : ℕ → Matrix ι ι ℝ),
      (∀ n, x n ∈ Ω) ∧ (∀ n, (p n, X n) ∈ ellipticSuperjet Ω u (x n)) ∧
      Tendsto x atTop (𝓝 x₀) ∧ Tendsto (u ∘ x) atTop (𝓝 (u x₀)) ∧
      Tendsto p atTop (𝓝 pX.1) ∧ Tendsto X atTop (𝓝 pX.2)}

/-- Definitional unfolding of `TauCeti.PDE.ellipticSuperjetClosure`. -/
theorem ellipticSuperjetClosure_def (Ω : Set (EuclideanSpace ℝ ι)) (u : EuclideanSpace ℝ ι → ℝ)
    (x₀ : EuclideanSpace ℝ ι) :
    ellipticSuperjetClosure Ω u x₀ =
      {pX | pX.2.IsSymm ∧
        ∃ (x : ℕ → EuclideanSpace ℝ ι) (p : ℕ → EuclideanSpace ℝ ι) (X : ℕ → Matrix ι ι ℝ),
          (∀ n, x n ∈ Ω) ∧ (∀ n, (p n, X n) ∈ ellipticSuperjet Ω u (x n)) ∧
          Tendsto x atTop (𝓝 x₀) ∧ Tendsto (u ∘ x) atTop (𝓝 (u x₀)) ∧
          Tendsto p atTop (𝓝 pX.1) ∧ Tendsto X atTop (𝓝 pX.2)} := by
  rw [ellipticSuperjetClosure]

theorem mem_ellipticSuperjetClosure_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSuperjetClosure Ω u x₀ ↔
      X.IsSymm ∧
        ∃ (x : ℕ → EuclideanSpace ℝ ι) (pSeq : ℕ → EuclideanSpace ℝ ι)
          (XSeq : ℕ → Matrix ι ι ℝ),
          (∀ n, x n ∈ Ω) ∧ (∀ n, (pSeq n, XSeq n) ∈ ellipticSuperjet Ω u (x n)) ∧
          Tendsto x atTop (𝓝 x₀) ∧ Tendsto (u ∘ x) atTop (𝓝 (u x₀)) ∧
          Tendsto pSeq atTop (𝓝 p) ∧ Tendsto XSeq atTop (𝓝 X) := by
  rw [ellipticSuperjetClosure_def]; rfl

/-- The second-order matrix of an elliptic superjet closure element is symmetric. -/
theorem isSymm_of_mem_ellipticSuperjetClosure {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    (h : (p, X) ∈ ellipticSuperjetClosure Ω u x₀) : X.IsSymm :=
  (mem_ellipticSuperjetClosure_iff.mp h).1

/-- Closure `J̄^{2,-}_Ω u(x₀) = -J̄^{2,+}_Ω (-u)(x₀)` of the elliptic subjet. -/
def ellipticSubjetClosure (Ω : Set (EuclideanSpace ℝ ι)) (u : EuclideanSpace ℝ ι → ℝ)
    (x₀ : EuclideanSpace ℝ ι) : Set (EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {pX | (-pX.1, -pX.2) ∈ ellipticSuperjetClosure Ω (-u) x₀}

/-- Definitional unfolding of `TauCeti.PDE.ellipticSubjetClosure`. -/
theorem ellipticSubjetClosure_def (Ω : Set (EuclideanSpace ℝ ι)) (u : EuclideanSpace ℝ ι → ℝ)
    (x₀ : EuclideanSpace ℝ ι) :
    ellipticSubjetClosure Ω u x₀ = {pX | (-pX.1, -pX.2) ∈ ellipticSuperjetClosure Ω (-u) x₀} := by
  rw [ellipticSubjetClosure]

/-- Duality between elliptic subjet closures and superjet closures. -/
theorem mem_ellipticSubjetClosure_iff_neg {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSubjetClosure Ω u x₀ ↔ (-p, -X) ∈ ellipticSuperjetClosure Ω (-u) x₀ := by
  rw [ellipticSubjetClosure_def]; rfl

theorem mem_ellipticSubjetClosure_iff {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} :
    (p, X) ∈ ellipticSubjetClosure Ω u x₀ ↔
      X.IsSymm ∧
        ∃ (x : ℕ → EuclideanSpace ℝ ι) (pSeq : ℕ → EuclideanSpace ℝ ι)
          (XSeq : ℕ → Matrix ι ι ℝ),
          (∀ n, x n ∈ Ω) ∧ (∀ n, (pSeq n, XSeq n) ∈ ellipticSubjet Ω u (x n)) ∧
          Tendsto x atTop (𝓝 x₀) ∧ Tendsto (u ∘ x) atTop (𝓝 (u x₀)) ∧
          Tendsto pSeq atTop (𝓝 p) ∧ Tendsto XSeq atTop (𝓝 X) := by
  rw [mem_ellipticSubjetClosure_iff_neg, mem_ellipticSuperjetClosure_iff]
  constructor
  · rintro ⟨hX, x, pSeq, XSeq, hxΩ, hjet, hx, hu, hp, hXlim⟩
    exact ⟨isSymm_neg_iff.mp hX, x, fun n ↦ -pSeq n, fun n ↦ -XSeq n, hxΩ,
      fun n ↦ mem_ellipticSubjet_iff_neg.mpr (by simpa using hjet n),
      hx, by simpa [Function.comp_def] using hu.neg,
      by simpa using hp.neg, by simpa using hXlim.neg⟩
  · rintro ⟨hX, x, pSeq, XSeq, hxΩ, hjet, hx, hu, hp, hXlim⟩
    exact ⟨isSymm_neg_iff.mpr hX, x, fun n ↦ -pSeq n, fun n ↦ -XSeq n, hxΩ,
      fun n ↦ mem_ellipticSubjet_iff_neg.mp (hjet n), hx, hu.neg, hp.neg, hXlim.neg⟩

/-- The second-order matrix of an elliptic subjet closure element is symmetric. -/
theorem isSymm_of_mem_ellipticSubjetClosure {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    (h : (p, X) ∈ ellipticSubjetClosure Ω u x₀) : X.IsSymm :=
  (mem_ellipticSubjetClosure_iff.mp h).1

/-- Restricting the spatial domain enlarges the elliptic superjet. -/
theorem ellipticSuperjet_mono {Ω Ω' : Set (EuclideanSpace ℝ ι)} (hsub : Ω' ⊆ Ω)
    (u : EuclideanSpace ℝ ι → ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ellipticSuperjet Ω u x₀ ⊆ ellipticSuperjet Ω' u x₀ := by
  rintro ⟨p, X⟩ h
  rw [mem_ellipticSuperjet_iff] at h ⊢
  refine ⟨h.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hle⟩ := h.2 ε hε
  exact ⟨δ, hδ, fun x hx hdist ↦ hle x (hsub hx) hdist⟩

/-- Restricting the spatial domain enlarges the elliptic subjet. -/
theorem ellipticSubjet_mono {Ω Ω' : Set (EuclideanSpace ℝ ι)} (hsub : Ω' ⊆ Ω)
    (u : EuclideanSpace ℝ ι → ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ellipticSubjet Ω u x₀ ⊆ ellipticSubjet Ω' u x₀ := by
  rintro ⟨p, X⟩ h
  exact mem_ellipticSubjet_iff_neg.mpr
    (ellipticSuperjet_mono hsub (-u) x₀ (mem_ellipticSubjet_iff_neg.mp h))

/-- Locality of the elliptic superjet: it depends only on `Ω ∩ Metric.ball x₀ r` for any `r > 0`. -/
theorem ellipticSuperjet_congr_nhds {Ω Ω' : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r)
    (hEq : Ω ∩ Metric.ball x₀ r = Ω' ∩ Metric.ball x₀ r) :
    ellipticSuperjet Ω u x₀ = ellipticSuperjet Ω' u x₀ := by
  have hdir : ∀ {A B : Set (EuclideanSpace ℝ ι)},
      A ∩ Metric.ball x₀ r = B ∩ Metric.ball x₀ r →
      ellipticSuperjet A u x₀ ⊆ ellipticSuperjet B u x₀ := by
    intro A B hAB ⟨p, X⟩ h
    rw [mem_ellipticSuperjet_iff] at h ⊢
    refine ⟨h.1, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hle⟩ := h.2 ε hε
    refine ⟨min δ r, lt_min hδ hr, fun x hxB hdist ↦ ?_⟩
    have hxBall : x ∈ Metric.ball x₀ r := by
      simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hdist (min_le_right _ _)
    have hxA : x ∈ A ∩ Metric.ball x₀ r := by rw [hAB]; exact ⟨hxB, hxBall⟩
    exact hle x hxA.1 (lt_of_lt_of_le hdist (min_le_left _ _))
  exact Set.Subset.antisymm (hdir hEq) (hdir hEq.symm)

/-- Locality of the elliptic subjet. -/
theorem ellipticSubjet_congr_nhds {Ω Ω' : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ : EuclideanSpace ℝ ι} {r : ℝ} (hr : 0 < r)
    (hEq : Ω ∩ Metric.ball x₀ r = Ω' ∩ Metric.ball x₀ r) :
    ellipticSubjet Ω u x₀ = ellipticSubjet Ω' u x₀ := by
  ext ⟨p, X⟩
  simp only [mem_ellipticSubjet_iff_neg, ellipticSuperjet_congr_nhds hr hEq]

/-- Every elliptic superjet element at `x₀ ∈ Ω` belongs to the closure `J̄^{2,+}_Ω u(x₀)`. -/
theorem mem_ellipticSuperjetClosure_of_mem {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    (hx₀ : x₀ ∈ Ω) (h : (p, X) ∈ ellipticSuperjet Ω u x₀) :
    (p, X) ∈ ellipticSuperjetClosure Ω u x₀ :=
  mem_ellipticSuperjetClosure_iff.mpr
    ⟨isSymm_of_mem_ellipticSuperjet h, fun _ ↦ x₀, fun _ ↦ p, fun _ ↦ X,
      fun _ ↦ hx₀, fun _ ↦ h, tendsto_const_nhds, tendsto_const_nhds,
      tendsto_const_nhds, tendsto_const_nhds⟩

/-- Every elliptic subjet element at `x₀ ∈ Ω` belongs to the closure `J̄^{2,-}_Ω u(x₀)`. -/
theorem mem_ellipticSubjetClosure_of_mem {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    (hx₀ : x₀ ∈ Ω) (h : (p, X) ∈ ellipticSubjet Ω u x₀) :
    (p, X) ∈ ellipticSubjetClosure Ω u x₀ :=
  mem_ellipticSubjetClosure_iff_neg.mpr
    (mem_ellipticSuperjetClosure_of_mem hx₀ (mem_ellipticSubjet_iff_neg.mp h))

/-- Closedness (diagonal-sequence property) of the elliptic superjet closure. -/
theorem mem_ellipticSuperjetClosure_of_tendsto {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ ι} {pSeq : ℕ → EuclideanSpace ℝ ι}
    {XSeq : ℕ → Matrix ι ι ℝ}
    (hjet : ∀ k, (pSeq k, XSeq k) ∈ ellipticSuperjetClosure Ω u (xSeq k))
    (hx : Tendsto xSeq atTop (𝓝 x₀)) (hu : Tendsto (u ∘ xSeq) atTop (𝓝 (u x₀)))
    (hp : Tendsto pSeq atTop (𝓝 p)) (hX : Tendsto XSeq atTop (𝓝 X)) :
    (p, X) ∈ ellipticSuperjetClosure Ω u x₀ := by
  have hX_symm : X.IsSymm :=
    isSymm_of_tendsto (fun k ↦ isSymm_of_mem_ellipticSuperjetClosure (hjet k)) hX
  have hstep : ∀ k : ℕ, ∃ (y : EuclideanSpace ℝ ι) (q : EuclideanSpace ℝ ι) (Y : Matrix ι ι ℝ),
      y ∈ Ω ∧ (q, Y) ∈ ellipticSuperjet Ω u y ∧
      dist y (xSeq k) < ((k : ℝ) + 1)⁻¹ ∧ dist (u y) (u (xSeq k)) < ((k : ℝ) + 1)⁻¹ ∧
      dist q (pSeq k) < ((k : ℝ) + 1)⁻¹ ∧ ∀ i j, |Y i j - XSeq k i j| < ((k : ℝ) + 1)⁻¹ := by
    intro k
    obtain ⟨_, ySeq, qSeq, YSeq, hyΩ, hyjet, hy, hyu, hq, hY⟩ :=
      mem_ellipticSuperjetClosure_iff.mp (hjet k)
    have hε : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨n, h1n, h2n, h3n, h4n⟩ :=
      ((Metric.tendsto_nhds.mp hy _ hε).and ((Metric.tendsto_nhds.mp hyu _ hε).and
        ((Metric.tendsto_nhds.mp hq _ hε).and (tendsto_matrix_iff.mp hY _ hε)))).exists
    exact ⟨ySeq n, qSeq n, YSeq n, hyΩ n, hyjet n, h1n, h2n, h3n, h4n⟩
  choose y q Y hyΩ hyjet hy_d hu_d hq_d hY_d using hstep
  exact mem_ellipticSuperjetClosure_iff.mpr
    ⟨hX_symm, y, q, Y, hyΩ, hyjet,
      tendsto_of_dist_lt_inv hx hy_d, tendsto_of_dist_lt_inv hu hu_d,
      tendsto_of_dist_lt_inv hp hq_d, tendsto_matrix_of_abs_sub_lt_inv hX hY_d⟩

/-- Closedness (diagonal-sequence property) of the elliptic subjet closure. -/
theorem mem_ellipticSubjetClosure_of_tendsto {Ω : Set (EuclideanSpace ℝ ι)}
    {u : EuclideanSpace ℝ ι → ℝ} {x₀ p : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ ι} {pSeq : ℕ → EuclideanSpace ℝ ι}
    {XSeq : ℕ → Matrix ι ι ℝ}
    (hjet : ∀ k, (pSeq k, XSeq k) ∈ ellipticSubjetClosure Ω u (xSeq k))
    (hx : Tendsto xSeq atTop (𝓝 x₀)) (hu : Tendsto (u ∘ xSeq) atTop (𝓝 (u x₀)))
    (hp : Tendsto pSeq atTop (𝓝 p)) (hX : Tendsto XSeq atTop (𝓝 X)) :
    (p, X) ∈ ellipticSubjetClosure Ω u x₀ :=
  mem_ellipticSubjetClosure_iff_neg.mpr <|
    mem_ellipticSuperjetClosure_of_tendsto
      (fun k ↦ mem_ellipticSubjetClosure_iff_neg.mp (hjet k)) hx hu.neg hp.neg hX.neg

@[simp]
theorem ellipticSuperjet_add_const (Ω : Set (EuclideanSpace ℝ ι)) (u : EuclideanSpace ℝ ι → ℝ)
    (c : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ellipticSuperjet Ω (fun x ↦ u x + c) x₀ = ellipticSuperjet Ω u x₀ := by
  ext ⟨p, X⟩
  simp only [mem_ellipticSuperjet_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ exists_congr fun δ ↦
    and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ imp_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linarith

@[simp]
theorem ellipticSubjet_add_const (Ω : Set (EuclideanSpace ℝ ι)) (u : EuclideanSpace ℝ ι → ℝ)
    (c : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ellipticSubjet Ω (fun x ↦ u x + c) x₀ = ellipticSubjet Ω u x₀ := by
  ext ⟨p, X⟩
  have hneg : -(fun x ↦ u x + c) = fun x ↦ (-u) x + (-c) := by ext x; simp; ring
  simp only [mem_ellipticSubjet_iff_neg, hneg, ellipticSuperjet_add_const]

@[simp]
theorem ellipticSuperjetClosure_add_const (Ω : Set (EuclideanSpace ℝ ι))
    (u : EuclideanSpace ℝ ι → ℝ) (c : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ellipticSuperjetClosure Ω (fun x ↦ u x + c) x₀ = ellipticSuperjetClosure Ω u x₀ := by
  ext ⟨p, X⟩
  simp only [mem_ellipticSuperjetClosure_iff, ellipticSuperjet_add_const]
  refine and_congr_right fun _ ↦ exists₃_congr fun x pSeq XSeq ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ h.add_const c⟩
  simpa [Function.comp_def] using h.sub_const c

@[simp]
theorem ellipticSubjetClosure_add_const (Ω : Set (EuclideanSpace ℝ ι))
    (u : EuclideanSpace ℝ ι → ℝ) (c : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ellipticSubjetClosure Ω (fun x ↦ u x + c) x₀ = ellipticSubjetClosure Ω u x₀ := by
  ext ⟨p, X⟩
  have hneg : -(fun x ↦ u x + c) = fun x ↦ (-u) x + (-c) := by ext x; simp; ring
  simp only [mem_ellipticSubjetClosure_iff_neg, hneg, ellipticSuperjetClosure_add_const]

@[simp]
theorem ellipticSuperjetClosure_empty (u : EuclideanSpace ℝ ι → ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ellipticSuperjetClosure ∅ u x₀ = ∅ := by
  ext ⟨p, X⟩
  simp only [mem_ellipticSuperjetClosure_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro _ ⟨x, _, _, hx, _⟩
  exact hx 0

@[simp]
theorem ellipticSubjetClosure_empty (u : EuclideanSpace ℝ ι → ℝ) (x₀ : EuclideanSpace ℝ ι) :
    ellipticSubjetClosure ∅ u x₀ = ∅ := by
  ext ⟨p, X⟩
  simp [mem_ellipticSubjetClosure_iff_neg]

end EllipticSemijet

/-! ### Multi-time one-sided parabolic semijets and closures -/

section MultiTimeParabolicSemijet

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Multi-time one-sided parabolic superjet `𝒫^{2,+}_{Ω × S} u(x₀, t₀)`: triples `(a, p, X)` with
symmetric `X` such that
`u x t ≤ u x₀ t₀ + ∑ i, a i * (t i - t₀ i) + ⟪p, x - x₀⟫ + ½ (x - x₀)ᵀ X (x - x₀)`
up to `o(∑ i, (t₀ i - t i) + ‖x - x₀‖²)` as `x → x₀` in `Ω` and `t i → t₀ i` from below
(`t i ≤ t₀ i`) in `S`. -/
def parabolicSuperjet (Ω : Set (EuclideanSpace ℝ ι)) (S : Set (κ → ℝ))
    (u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : κ → ℝ) :
    Set ((κ → ℝ) × EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {apX | apX.2.2.IsSymm ∧
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, ∀ t ∈ S, (∀ i, t i ≤ t₀ i) →
      ‖x - x₀‖ < δ → (∑ i, (t₀ i - t i)) < δ →
        u x t ≤ u x₀ t₀ + (∑ i, apX.1 i * (t i - t₀ i)) + ⟪apX.2.1, x - x₀⟫ +
          (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (apX.2.2 *ᵥ (x - x₀).ofLp)) +
          ε * ((∑ i, (t₀ i - t i)) + ‖x - x₀‖ ^ 2)}

/-- Definitional unfolding of `TauCeti.PDE.parabolicSuperjet`. -/
theorem parabolicSuperjet_def (Ω : Set (EuclideanSpace ℝ ι)) (S : Set (κ → ℝ))
    (u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : κ → ℝ) :
    parabolicSuperjet Ω S u x₀ t₀ =
      {apX | apX.2.2.IsSymm ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, ∀ t ∈ S, (∀ i, t i ≤ t₀ i) →
          ‖x - x₀‖ < δ → (∑ i, (t₀ i - t i)) < δ →
            u x t ≤ u x₀ t₀ + (∑ i, apX.1 i * (t i - t₀ i)) + ⟪apX.2.1, x - x₀⟫ +
              (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (apX.2.2 *ᵥ (x - x₀).ofLp)) +
              ε * ((∑ i, (t₀ i - t i)) + ‖x - x₀‖ ^ 2)} := by
  rw [parabolicSuperjet]

theorem mem_parabolicSuperjet_iff {Ω : Set (EuclideanSpace ℝ ι)} {S : Set (κ → ℝ)}
    {u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : κ → ℝ}
    {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSuperjet Ω S u x₀ t₀ ↔
      X.IsSymm ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, ∀ t ∈ S, (∀ i, t i ≤ t₀ i) →
          ‖x - x₀‖ < δ → (∑ i, (t₀ i - t i)) < δ →
            u x t ≤ u x₀ t₀ + (∑ i, a i * (t i - t₀ i)) + ⟪p, x - x₀⟫ +
              (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (X *ᵥ (x - x₀).ofLp)) +
              ε * ((∑ i, (t₀ i - t i)) + ‖x - x₀‖ ^ 2) := by
  rw [parabolicSuperjet_def]; rfl

/-- The second-order matrix of a multi-time parabolic superjet element is symmetric. -/
theorem isSymm_of_mem_parabolicSuperjet {Ω : Set (EuclideanSpace ℝ ι)} {S : Set (κ → ℝ)}
    {u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : κ → ℝ}
    {X : Matrix ι ι ℝ} (h : (a, p, X) ∈ parabolicSuperjet Ω S u x₀ t₀) : X.IsSymm :=
  (mem_parabolicSuperjet_iff.mp h).1

/-- Restricting a multi-time parabolic superjet element at `t₀ ∈ S` to the spatial slice `t = t₀`
yields an elliptic superjet element. -/
theorem mem_ellipticSuperjet_of_mem_parabolicSuperjet {Ω : Set (EuclideanSpace ℝ ι)}
    {S : Set (κ → ℝ)} {u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ} {x₀ p : EuclideanSpace ℝ ι}
    {t₀ a : κ → ℝ} {X : Matrix ι ι ℝ} (ht₀ : t₀ ∈ S)
    (h : (a, p, X) ∈ parabolicSuperjet Ω S u x₀ t₀) :
    (p, X) ∈ ellipticSuperjet Ω (fun x ↦ u x t₀) x₀ := by
  rw [mem_parabolicSuperjet_iff] at h
  rw [mem_ellipticSuperjet_iff]
  refine ⟨h.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hle⟩ := h.2 ε hε
  refine ⟨δ, hδ, fun x hx hdx ↦ ?_⟩
  simpa using hle x hx t₀ ht₀ (fun _ ↦ le_rfl) hdx (by simpa using hδ)

/-- Multi-time one-sided parabolic subjet `𝒫^{2,-}_{Ω × S} u(x₀, t₀)`. -/
def parabolicSubjet (Ω : Set (EuclideanSpace ℝ ι)) (S : Set (κ → ℝ))
    (u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : κ → ℝ) :
    Set ((κ → ℝ) × EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {apX | (-apX.1, -apX.2.1, -apX.2.2) ∈ parabolicSuperjet Ω S (fun x t ↦ -u x t) x₀ t₀}

/-- Definitional unfolding of `TauCeti.PDE.parabolicSubjet`. -/
theorem parabolicSubjet_def (Ω : Set (EuclideanSpace ℝ ι)) (S : Set (κ → ℝ))
    (u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : κ → ℝ) :
    parabolicSubjet Ω S u x₀ t₀ =
      {apX | (-apX.1, -apX.2.1, -apX.2.2) ∈ parabolicSuperjet Ω S (fun x t ↦ -u x t) x₀ t₀} := by
  rw [parabolicSubjet]

/-- Duality between multi-time parabolic subjets and superjets. -/
theorem mem_parabolicSubjet_iff_neg {Ω : Set (EuclideanSpace ℝ ι)} {S : Set (κ → ℝ)}
    {u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : κ → ℝ}
    {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSubjet Ω S u x₀ t₀ ↔
      (-a, -p, -X) ∈ parabolicSuperjet Ω S (fun x t ↦ -u x t) x₀ t₀ := by
  rw [parabolicSubjet_def]; rfl

theorem mem_parabolicSubjet_iff {Ω : Set (EuclideanSpace ℝ ι)} {S : Set (κ → ℝ)}
    {u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : κ → ℝ}
    {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSubjet Ω S u x₀ t₀ ↔
      X.IsSymm ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, ∀ t ∈ S, (∀ i, t i ≤ t₀ i) →
          ‖x - x₀‖ < δ → (∑ i, (t₀ i - t i)) < δ →
            u x₀ t₀ + (∑ i, a i * (t i - t₀ i)) + ⟪p, x - x₀⟫ +
              (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (X *ᵥ (x - x₀).ofLp)) -
              ε * ((∑ i, (t₀ i - t i)) + ‖x - x₀‖ ^ 2) ≤ u x t := by
  rw [mem_parabolicSubjet_iff_neg, mem_parabolicSuperjet_iff]
  refine and_congr isSymm_neg_iff <| forall₂_congr fun ε _ ↦ exists_congr fun δ ↦
    and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ forall₂_congr fun t _ ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  have hsum : (∑ i, (-a) i * (t i - t₀ i)) = -(∑ i, a i * (t i - t₀ i)) := by
    simp [Finset.sum_neg_distrib]
  simp only [hsum, inner_neg_left, Matrix.neg_mulVec, dotProduct_neg]
  constructor <;> intro h <;> linarith

/-- The second-order matrix of a multi-time parabolic subjet element is symmetric. -/
theorem isSymm_of_mem_parabolicSubjet {Ω : Set (EuclideanSpace ℝ ι)} {S : Set (κ → ℝ)}
    {u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : κ → ℝ}
    {X : Matrix ι ι ℝ} (h : (a, p, X) ∈ parabolicSubjet Ω S u x₀ t₀) : X.IsSymm :=
  (mem_parabolicSubjet_iff.mp h).1

/-- Restricting a multi-time parabolic subjet element at `t₀ ∈ S` to the spatial slice `t = t₀`
yields an elliptic subjet element. -/
theorem mem_ellipticSubjet_of_mem_parabolicSubjet {Ω : Set (EuclideanSpace ℝ ι)} {S : Set (κ → ℝ)}
    {u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : κ → ℝ}
    {X : Matrix ι ι ℝ} (ht₀ : t₀ ∈ S) (h : (a, p, X) ∈ parabolicSubjet Ω S u x₀ t₀) :
    (p, X) ∈ ellipticSubjet Ω (fun x ↦ u x t₀) x₀ :=
  mem_ellipticSubjet_iff_neg.mpr <|
    mem_ellipticSuperjet_of_mem_parabolicSuperjet ht₀ (mem_parabolicSubjet_iff_neg.mp h)

/-- Closure `𝒫̄^{2,+}_{Ω × S} u(x₀, t₀)` of the multi-time one-sided parabolic superjet. -/
def parabolicSuperjetClosure (Ω : Set (EuclideanSpace ℝ ι)) (S : Set (κ → ℝ))
    (u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : κ → ℝ) :
    Set ((κ → ℝ) × EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {apX | apX.2.2.IsSymm ∧
    ∃ (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ → κ → ℝ)
      (a : ℕ → κ → ℝ) (p : ℕ → EuclideanSpace ℝ ι) (X : ℕ → Matrix ι ι ℝ),
      (∀ n, x n ∈ Ω) ∧ (∀ n, t n ∈ S) ∧ (∀ n i, t n i ≤ t₀ i) ∧
      (∀ n, (a n, p n, X n) ∈ parabolicSuperjet Ω S u (x n) (t n)) ∧
      Tendsto x atTop (𝓝 x₀) ∧ Tendsto t atTop (𝓝 t₀) ∧
      Tendsto (fun n ↦ u (x n) (t n)) atTop (𝓝 (u x₀ t₀)) ∧
      Tendsto a atTop (𝓝 apX.1) ∧ Tendsto p atTop (𝓝 apX.2.1) ∧ Tendsto X atTop (𝓝 apX.2.2)}

/-- Definitional unfolding of `TauCeti.PDE.parabolicSuperjetClosure`. -/
theorem parabolicSuperjetClosure_def (Ω : Set (EuclideanSpace ℝ ι)) (S : Set (κ → ℝ))
    (u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : κ → ℝ) :
    parabolicSuperjetClosure Ω S u x₀ t₀ =
      {apX | apX.2.2.IsSymm ∧
        ∃ (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ → κ → ℝ)
          (a : ℕ → κ → ℝ) (p : ℕ → EuclideanSpace ℝ ι) (X : ℕ → Matrix ι ι ℝ),
          (∀ n, x n ∈ Ω) ∧ (∀ n, t n ∈ S) ∧ (∀ n i, t n i ≤ t₀ i) ∧
          (∀ n, (a n, p n, X n) ∈ parabolicSuperjet Ω S u (x n) (t n)) ∧
          Tendsto x atTop (𝓝 x₀) ∧ Tendsto t atTop (𝓝 t₀) ∧
          Tendsto (fun n ↦ u (x n) (t n)) atTop (𝓝 (u x₀ t₀)) ∧
          Tendsto a atTop (𝓝 apX.1) ∧ Tendsto p atTop (𝓝 apX.2.1) ∧
          Tendsto X atTop (𝓝 apX.2.2)} := by
  rw [parabolicSuperjetClosure]

theorem mem_parabolicSuperjetClosure_iff {Ω : Set (EuclideanSpace ℝ ι)} {S : Set (κ → ℝ)}
    {u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : κ → ℝ}
    {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSuperjetClosure Ω S u x₀ t₀ ↔
      X.IsSymm ∧
        ∃ (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ → κ → ℝ)
          (aSeq : ℕ → κ → ℝ) (pSeq : ℕ → EuclideanSpace ℝ ι) (XSeq : ℕ → Matrix ι ι ℝ),
          (∀ n, x n ∈ Ω) ∧ (∀ n, t n ∈ S) ∧ (∀ n i, t n i ≤ t₀ i) ∧
          (∀ n, (aSeq n, pSeq n, XSeq n) ∈ parabolicSuperjet Ω S u (x n) (t n)) ∧
          Tendsto x atTop (𝓝 x₀) ∧ Tendsto t atTop (𝓝 t₀) ∧
          Tendsto (fun n ↦ u (x n) (t n)) atTop (𝓝 (u x₀ t₀)) ∧
          Tendsto aSeq atTop (𝓝 a) ∧ Tendsto pSeq atTop (𝓝 p) ∧ Tendsto XSeq atTop (𝓝 X) := by
  rw [parabolicSuperjetClosure_def]; rfl

/-- The second-order matrix of a multi-time parabolic superjet closure element is symmetric. -/
theorem isSymm_of_mem_parabolicSuperjetClosure {Ω : Set (EuclideanSpace ℝ ι)} {S : Set (κ → ℝ)}
    {u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : κ → ℝ}
    {X : Matrix ι ι ℝ} (h : (a, p, X) ∈ parabolicSuperjetClosure Ω S u x₀ t₀) : X.IsSymm :=
  (mem_parabolicSuperjetClosure_iff.mp h).1

/-- Closure `𝒫̄^{2,-}_{Ω × S} u(x₀, t₀)` of the multi-time one-sided parabolic subjet. -/
def parabolicSubjetClosure (Ω : Set (EuclideanSpace ℝ ι)) (S : Set (κ → ℝ))
    (u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : κ → ℝ) :
    Set ((κ → ℝ) × EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {apX | (-apX.1, -apX.2.1, -apX.2.2) ∈ parabolicSuperjetClosure Ω S (fun x t ↦ -u x t) x₀ t₀}

/-- Definitional unfolding of `TauCeti.PDE.parabolicSubjetClosure`. -/
theorem parabolicSubjetClosure_def (Ω : Set (EuclideanSpace ℝ ι)) (S : Set (κ → ℝ))
    (u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : κ → ℝ) :
    parabolicSubjetClosure Ω S u x₀ t₀ =
      {apX |
        (-apX.1, -apX.2.1, -apX.2.2) ∈ parabolicSuperjetClosure Ω S (fun x t ↦ -u x t) x₀ t₀} := by
  rw [parabolicSubjetClosure]

/-- Duality between multi-time parabolic subjet closures and superjet closures. -/
theorem mem_parabolicSubjetClosure_iff_neg {Ω : Set (EuclideanSpace ℝ ι)} {S : Set (κ → ℝ)}
    {u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : κ → ℝ}
    {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSubjetClosure Ω S u x₀ t₀ ↔
      (-a, -p, -X) ∈ parabolicSuperjetClosure Ω S (fun x t ↦ -u x t) x₀ t₀ := by
  rw [parabolicSubjetClosure_def]; rfl

theorem mem_parabolicSubjetClosure_iff {Ω : Set (EuclideanSpace ℝ ι)} {S : Set (κ → ℝ)}
    {u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : κ → ℝ}
    {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSubjetClosure Ω S u x₀ t₀ ↔
      X.IsSymm ∧
        ∃ (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ → κ → ℝ)
          (aSeq : ℕ → κ → ℝ) (pSeq : ℕ → EuclideanSpace ℝ ι) (XSeq : ℕ → Matrix ι ι ℝ),
          (∀ n, x n ∈ Ω) ∧ (∀ n, t n ∈ S) ∧ (∀ n i, t n i ≤ t₀ i) ∧
          (∀ n, (aSeq n, pSeq n, XSeq n) ∈ parabolicSubjet Ω S u (x n) (t n)) ∧
          Tendsto x atTop (𝓝 x₀) ∧ Tendsto t atTop (𝓝 t₀) ∧
          Tendsto (fun n ↦ u (x n) (t n)) atTop (𝓝 (u x₀ t₀)) ∧
          Tendsto aSeq atTop (𝓝 a) ∧ Tendsto pSeq atTop (𝓝 p) ∧ Tendsto XSeq atTop (𝓝 X) := by
  rw [mem_parabolicSubjetClosure_iff_neg, mem_parabolicSuperjetClosure_iff]
  constructor
  · rintro ⟨hX, x, t, aSeq, pSeq, XSeq, hxΩ, htS, htle, hjet, hx, ht, hu, ha, hp, hXlim⟩
    exact ⟨isSymm_neg_iff.mp hX, x, t, fun n ↦ -aSeq n, fun n ↦ -pSeq n, fun n ↦ -XSeq n,
      hxΩ, htS, htle, fun n ↦ mem_parabolicSubjet_iff_neg.mpr (by simpa using hjet n),
      hx, ht, by simpa using hu.neg, by simpa using ha.neg,
      by simpa using hp.neg, by simpa using hXlim.neg⟩
  · rintro ⟨hX, x, t, aSeq, pSeq, XSeq, hxΩ, htS, htle, hjet, hx, ht, hu, ha, hp, hXlim⟩
    exact ⟨isSymm_neg_iff.mpr hX, x, t, fun n ↦ -aSeq n, fun n ↦ -pSeq n, fun n ↦ -XSeq n,
      hxΩ, htS, htle, fun n ↦ mem_parabolicSubjet_iff_neg.mp (hjet n),
      hx, ht, hu.neg, ha.neg, hp.neg, hXlim.neg⟩

/-- The second-order matrix of a multi-time parabolic subjet closure element is symmetric. -/
theorem isSymm_of_mem_parabolicSubjetClosure {Ω : Set (EuclideanSpace ℝ ι)} {S : Set (κ → ℝ)}
    {u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : κ → ℝ}
    {X : Matrix ι ι ℝ} (h : (a, p, X) ∈ parabolicSubjetClosure Ω S u x₀ t₀) : X.IsSymm :=
  (mem_parabolicSubjetClosure_iff.mp h).1

/-- Restricting the space-time domain enlarges the multi-time parabolic superjet. -/
theorem parabolicSuperjet_mono {Ω Ω' : Set (EuclideanSpace ℝ ι)} {S S' : Set (κ → ℝ)}
    (hΩ : Ω' ⊆ Ω) (hS : S' ⊆ S) (u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ)
    (x₀ : EuclideanSpace ℝ ι) (t₀ : κ → ℝ) :
    parabolicSuperjet Ω S u x₀ t₀ ⊆ parabolicSuperjet Ω' S' u x₀ t₀ := by
  rintro ⟨a, p, X⟩ h
  rw [mem_parabolicSuperjet_iff] at h ⊢
  refine ⟨h.1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hle⟩ := h.2 ε hε
  exact ⟨δ, hδ, fun x hx t ht htle hdx hdt ↦ hle x (hΩ hx) t (hS ht) htle hdx hdt⟩

/-- Restricting the space-time domain enlarges the multi-time parabolic subjet. -/
theorem parabolicSubjet_mono {Ω Ω' : Set (EuclideanSpace ℝ ι)} {S S' : Set (κ → ℝ)}
    (hΩ : Ω' ⊆ Ω) (hS : S' ⊆ S) (u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ)
    (x₀ : EuclideanSpace ℝ ι) (t₀ : κ → ℝ) :
    parabolicSubjet Ω S u x₀ t₀ ⊆ parabolicSubjet Ω' S' u x₀ t₀ := by
  rintro ⟨a, p, X⟩ h
  exact mem_parabolicSubjet_iff_neg.mpr
    (parabolicSuperjet_mono hΩ hS (fun x t ↦ -u x t) x₀ t₀ (mem_parabolicSubjet_iff_neg.mp h))

/-- Locality of the multi-time one-sided parabolic superjet: it depends only on a spatial
neighborhood of `x₀` and a one-sided backward time neighborhood
`{t | (∀ i, t i ≤ t₀ i) ∧ ∑ i, (t₀ i - t i) < r}`. -/
theorem parabolicSuperjet_congr_nhds {Ω Ω' : Set (EuclideanSpace ℝ ι)} {S S' : Set (κ → ℝ)}
    {u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ} {x₀ : EuclideanSpace ℝ ι} {t₀ : κ → ℝ} {r : ℝ}
    (hr : 0 < r) (hΩ : Ω ∩ Metric.ball x₀ r = Ω' ∩ Metric.ball x₀ r)
    (hS : S ∩ {t | (∀ i, t i ≤ t₀ i) ∧ (∑ i, (t₀ i - t i)) < r} =
      S' ∩ {t | (∀ i, t i ≤ t₀ i) ∧ (∑ i, (t₀ i - t i)) < r}) :
    parabolicSuperjet Ω S u x₀ t₀ = parabolicSuperjet Ω' S' u x₀ t₀ := by
  have hdir : ∀ {A B : Set (EuclideanSpace ℝ ι)} {C D : Set (κ → ℝ)},
      A ∩ Metric.ball x₀ r = B ∩ Metric.ball x₀ r →
      C ∩ {t | (∀ i, t i ≤ t₀ i) ∧ (∑ i, (t₀ i - t i)) < r} =
        D ∩ {t | (∀ i, t i ≤ t₀ i) ∧ (∑ i, (t₀ i - t i)) < r} →
      parabolicSuperjet A C u x₀ t₀ ⊆ parabolicSuperjet B D u x₀ t₀ := by
    intro A B C D hAB hCD ⟨a, p, X⟩ h
    rw [mem_parabolicSuperjet_iff] at h ⊢
    refine ⟨h.1, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hle⟩ := h.2 ε hε
    refine ⟨min δ r, lt_min hδ hr, fun x hxB t htD htle hdx hdt ↦ ?_⟩
    have hxBall : x ∈ Metric.ball x₀ r := by
      simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hdx (min_le_right _ _)
    have hxA : x ∈ A ∩ Metric.ball x₀ r := by rw [hAB]; exact ⟨hxB, hxBall⟩
    have htC : t ∈ C ∩ {t | (∀ i, t i ≤ t₀ i) ∧ (∑ i, (t₀ i - t i)) < r} := by
      rw [hCD]; exact ⟨htD, htle, lt_of_lt_of_le hdt (min_le_right _ _)⟩
    exact hle x hxA.1 t htC.1 htle
      (lt_of_lt_of_le hdx (min_le_left _ _)) (lt_of_lt_of_le hdt (min_le_left _ _))
  exact Set.Subset.antisymm (hdir hΩ hS) (hdir hΩ.symm hS.symm)

/-- Locality of the multi-time one-sided parabolic subjet. -/
theorem parabolicSubjet_congr_nhds {Ω Ω' : Set (EuclideanSpace ℝ ι)} {S S' : Set (κ → ℝ)}
    {u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ} {x₀ : EuclideanSpace ℝ ι} {t₀ : κ → ℝ} {r : ℝ}
    (hr : 0 < r) (hΩ : Ω ∩ Metric.ball x₀ r = Ω' ∩ Metric.ball x₀ r)
    (hS : S ∩ {t | (∀ i, t i ≤ t₀ i) ∧ (∑ i, (t₀ i - t i)) < r} =
      S' ∩ {t | (∀ i, t i ≤ t₀ i) ∧ (∑ i, (t₀ i - t i)) < r}) :
    parabolicSubjet Ω S u x₀ t₀ = parabolicSubjet Ω' S' u x₀ t₀ := by
  ext ⟨a, p, X⟩
  simp only [mem_parabolicSubjet_iff_neg, parabolicSuperjet_congr_nhds hr hΩ hS]

/-- Every multi-time parabolic superjet element at `(x₀, t₀) ∈ Ω × S` lies in the closure. -/
theorem mem_parabolicSuperjetClosure_of_mem {Ω : Set (EuclideanSpace ℝ ι)} {S : Set (κ → ℝ)}
    {u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : κ → ℝ}
    {X : Matrix ι ι ℝ} (hx₀ : x₀ ∈ Ω) (ht₀ : t₀ ∈ S)
    (h : (a, p, X) ∈ parabolicSuperjet Ω S u x₀ t₀) :
    (a, p, X) ∈ parabolicSuperjetClosure Ω S u x₀ t₀ :=
  mem_parabolicSuperjetClosure_iff.mpr
    ⟨isSymm_of_mem_parabolicSuperjet h, fun _ ↦ x₀, fun _ ↦ t₀, fun _ ↦ a, fun _ ↦ p, fun _ ↦ X,
      fun _ ↦ hx₀, fun _ ↦ ht₀, fun _ _ ↦ le_rfl, fun _ ↦ h,
      tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds,
      tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩

/-- Every multi-time parabolic subjet element at `(x₀, t₀) ∈ Ω × S` lies in the closure. -/
theorem mem_parabolicSubjetClosure_of_mem {Ω : Set (EuclideanSpace ℝ ι)} {S : Set (κ → ℝ)}
    {u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : κ → ℝ}
    {X : Matrix ι ι ℝ} (hx₀ : x₀ ∈ Ω) (ht₀ : t₀ ∈ S)
    (h : (a, p, X) ∈ parabolicSubjet Ω S u x₀ t₀) :
    (a, p, X) ∈ parabolicSubjetClosure Ω S u x₀ t₀ :=
  mem_parabolicSubjetClosure_iff_neg.mpr
    (mem_parabolicSuperjetClosure_of_mem hx₀ ht₀ (mem_parabolicSubjet_iff_neg.mp h))

/-- Closedness (diagonal-sequence property) of the multi-time parabolic superjet closure under
one-sided limits `t_k ≤ t₀`. -/
theorem mem_parabolicSuperjetClosure_of_tendsto {Ω : Set (EuclideanSpace ℝ ι)} {S : Set (κ → ℝ)}
    {u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : κ → ℝ}
    {X : Matrix ι ι ℝ} {xSeq : ℕ → EuclideanSpace ℝ ι} {tSeq : ℕ → κ → ℝ}
    {aSeq : ℕ → κ → ℝ} {pSeq : ℕ → EuclideanSpace ℝ ι} {XSeq : ℕ → Matrix ι ι ℝ}
    (htle : ∀ k i, tSeq k i ≤ t₀ i)
    (hjet : ∀ k, (aSeq k, pSeq k, XSeq k) ∈ parabolicSuperjetClosure Ω S u (xSeq k) (tSeq k))
    (hx : Tendsto xSeq atTop (𝓝 x₀)) (ht : Tendsto tSeq atTop (𝓝 t₀))
    (hu : Tendsto (fun k ↦ u (xSeq k) (tSeq k)) atTop (𝓝 (u x₀ t₀)))
    (ha : Tendsto aSeq atTop (𝓝 a)) (hp : Tendsto pSeq atTop (𝓝 p))
    (hX : Tendsto XSeq atTop (𝓝 X)) :
    (a, p, X) ∈ parabolicSuperjetClosure Ω S u x₀ t₀ := by
  have hX_symm : X.IsSymm :=
    isSymm_of_tendsto (fun k ↦ isSymm_of_mem_parabolicSuperjetClosure (hjet k)) hX
  have hstep : ∀ k : ℕ, ∃ (y : EuclideanSpace ℝ ι) (s : κ → ℝ)
      (b : κ → ℝ) (q : EuclideanSpace ℝ ι) (Y : Matrix ι ι ℝ),
      y ∈ Ω ∧ s ∈ S ∧ (∀ i, s i ≤ t₀ i) ∧ (b, q, Y) ∈ parabolicSuperjet Ω S u y s ∧
      dist y (xSeq k) < ((k : ℝ) + 1)⁻¹ ∧ dist s (tSeq k) < ((k : ℝ) + 1)⁻¹ ∧
      dist (u y s) (u (xSeq k) (tSeq k)) < ((k : ℝ) + 1)⁻¹ ∧
      dist b (aSeq k) < ((k : ℝ) + 1)⁻¹ ∧ dist q (pSeq k) < ((k : ℝ) + 1)⁻¹ ∧
      ∀ i j, |Y i j - XSeq k i j| < ((k : ℝ) + 1)⁻¹ := by
    intro k
    obtain ⟨_, ySeq, sSeq, bSeq, qSeq, YSeq, hyΩ, hsS, hsle, hyjet,
      hy, hs, hyu, hb, hq, hY⟩ := mem_parabolicSuperjetClosure_iff.mp (hjet k)
    have hε : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨n, h1n, h2n, h3n, h4n, h5n, h6n⟩ :=
      ((Metric.tendsto_nhds.mp hy _ hε).and ((Metric.tendsto_nhds.mp hs _ hε).and
        ((Metric.tendsto_nhds.mp hyu _ hε).and ((Metric.tendsto_nhds.mp hb _ hε).and
          ((Metric.tendsto_nhds.mp hq _ hε).and (tendsto_matrix_iff.mp hY _ hε)))))).exists
    exact ⟨ySeq n, sSeq n, bSeq n, qSeq n, YSeq n, hyΩ n, hsS n,
      fun i ↦ (hsle n i).trans (htle k i), hyjet n, h1n, h2n, h3n, h4n, h5n, h6n⟩
  choose y s b q Y hyΩ hsS hsle hyjet hy_d hs_d hu_d hb_d hq_d hY_d using hstep
  exact mem_parabolicSuperjetClosure_iff.mpr
    ⟨hX_symm, y, s, b, q, Y, hyΩ, hsS, hsle, hyjet,
      tendsto_of_dist_lt_inv hx hy_d, tendsto_of_dist_lt_inv ht hs_d,
      tendsto_of_dist_lt_inv hu hu_d, tendsto_of_dist_lt_inv ha hb_d,
      tendsto_of_dist_lt_inv hp hq_d, tendsto_matrix_of_abs_sub_lt_inv hX hY_d⟩

/-- Closedness (diagonal-sequence property) of the multi-time parabolic subjet closure. -/
theorem mem_parabolicSubjetClosure_of_tendsto {Ω : Set (EuclideanSpace ℝ ι)} {S : Set (κ → ℝ)}
    {u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : κ → ℝ}
    {X : Matrix ι ι ℝ} {xSeq : ℕ → EuclideanSpace ℝ ι} {tSeq : ℕ → κ → ℝ}
    {aSeq : ℕ → κ → ℝ} {pSeq : ℕ → EuclideanSpace ℝ ι} {XSeq : ℕ → Matrix ι ι ℝ}
    (htle : ∀ k i, tSeq k i ≤ t₀ i)
    (hjet : ∀ k, (aSeq k, pSeq k, XSeq k) ∈ parabolicSubjetClosure Ω S u (xSeq k) (tSeq k))
    (hx : Tendsto xSeq atTop (𝓝 x₀)) (ht : Tendsto tSeq atTop (𝓝 t₀))
    (hu : Tendsto (fun k ↦ u (xSeq k) (tSeq k)) atTop (𝓝 (u x₀ t₀)))
    (ha : Tendsto aSeq atTop (𝓝 a)) (hp : Tendsto pSeq atTop (𝓝 p))
    (hX : Tendsto XSeq atTop (𝓝 X)) :
    (a, p, X) ∈ parabolicSubjetClosure Ω S u x₀ t₀ :=
  mem_parabolicSubjetClosure_iff_neg.mpr <|
    mem_parabolicSuperjetClosure_of_tendsto htle
      (fun k ↦ mem_parabolicSubjetClosure_iff_neg.mp (hjet k))
      hx ht hu.neg ha.neg hp.neg hX.neg

@[simp]
theorem parabolicSuperjet_add_const (Ω : Set (EuclideanSpace ℝ ι)) (S : Set (κ → ℝ))
    (u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ) (c : ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : κ → ℝ) :
    parabolicSuperjet Ω S (fun x t ↦ u x t + c) x₀ t₀ = parabolicSuperjet Ω S u x₀ t₀ := by
  ext ⟨a, p, X⟩
  simp only [mem_parabolicSuperjet_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ exists_congr fun δ ↦
    and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ forall₂_congr fun t _ ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  constructor <;> intro h <;> linarith

@[simp]
theorem parabolicSubjet_add_const (Ω : Set (EuclideanSpace ℝ ι)) (S : Set (κ → ℝ))
    (u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ) (c : ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : κ → ℝ) :
    parabolicSubjet Ω S (fun x t ↦ u x t + c) x₀ t₀ = parabolicSubjet Ω S u x₀ t₀ := by
  ext ⟨a, p, X⟩
  have hneg : (fun x t ↦ -(u x t + c)) = fun x t ↦ (-u x t) + (-c) := by ext x t; ring
  simp only [mem_parabolicSubjet_iff_neg, hneg, parabolicSuperjet_add_const]

@[simp]
theorem parabolicSuperjetClosure_add_const (Ω : Set (EuclideanSpace ℝ ι)) (S : Set (κ → ℝ))
    (u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ) (c : ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : κ → ℝ) :
    parabolicSuperjetClosure Ω S (fun x t ↦ u x t + c) x₀ t₀ =
      parabolicSuperjetClosure Ω S u x₀ t₀ := by
  ext ⟨a, p, X⟩
  simp only [mem_parabolicSuperjetClosure_iff, parabolicSuperjet_add_const]
  refine and_congr_right fun _ ↦ exists₅_congr fun x t aSeq pSeq XSeq ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_left fun _ ↦ ⟨fun h ↦ by simpa using h.sub_const c, fun h ↦ h.add_const c⟩

@[simp]
theorem parabolicSubjetClosure_add_const (Ω : Set (EuclideanSpace ℝ ι)) (S : Set (κ → ℝ))
    (u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ) (c : ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : κ → ℝ) :
    parabolicSubjetClosure Ω S (fun x t ↦ u x t + c) x₀ t₀ =
      parabolicSubjetClosure Ω S u x₀ t₀ := by
  ext ⟨a, p, X⟩
  have hneg : (fun x t ↦ -(u x t + c)) = fun x t ↦ (-u x t) + (-c) := by ext x t; ring
  simp only [mem_parabolicSubjetClosure_iff_neg, hneg, parabolicSuperjetClosure_add_const]

@[simp]
theorem parabolicSuperjetClosure_empty_left (S : Set (κ → ℝ))
    (u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : κ → ℝ) :
    parabolicSuperjetClosure ∅ S u x₀ t₀ = ∅ := by
  ext ⟨a, p, X⟩
  simp only [mem_parabolicSuperjetClosure_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro _ ⟨x, _, _, _, _, hx, _⟩
  exact hx 0

@[simp]
theorem parabolicSuperjetClosure_empty_right (Ω : Set (EuclideanSpace ℝ ι))
    (u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : κ → ℝ) :
    parabolicSuperjetClosure Ω ∅ u x₀ t₀ = ∅ := by
  ext ⟨a, p, X⟩
  simp only [mem_parabolicSuperjetClosure_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro _ ⟨_, t, _, _, _, _, ht, _⟩
  exact ht 0

@[simp]
theorem parabolicSubjetClosure_empty_left (S : Set (κ → ℝ))
    (u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : κ → ℝ) :
    parabolicSubjetClosure ∅ S u x₀ t₀ = ∅ := by
  ext ⟨a, p, X⟩; simp [mem_parabolicSubjetClosure_iff_neg]

@[simp]
theorem parabolicSubjetClosure_empty_right (Ω : Set (EuclideanSpace ℝ ι))
    (u : EuclideanSpace ℝ ι → (κ → ℝ) → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : κ → ℝ) :
    parabolicSubjetClosure Ω ∅ u x₀ t₀ = ∅ := by
  ext ⟨a, p, X⟩; simp [mem_parabolicSubjetClosure_iff_neg]

end MultiTimeParabolicSemijet

/-! ### Single-time one-sided parabolic semijets and closures -/

section SingleTimeParabolicSemijet

variable {ι : Type*} [Fintype ι]

/-- Single-time one-sided parabolic superjet `𝒫^{2,+}_{Ω × I} u(x₀, t₀)` for
`u : EuclideanSpace ℝ ι → ℝ → ℝ`, defined as the `Fin 1` specialization of `parabolicSuperjet`. -/
def parabolicSuperjet1 (Ω : Set (EuclideanSpace ℝ ι)) (I : Set ℝ)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    Set (ℝ × EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {apX | (fun _ : Fin 1 ↦ apX.1, apX.2.1, apX.2.2) ∈
    parabolicSuperjet Ω {t : Fin 1 → ℝ | t 0 ∈ I} (fun x t ↦ u x (t 0)) x₀ (fun _ ↦ t₀)}

/-- Definitional unfolding of `TauCeti.PDE.parabolicSuperjet1`. -/
theorem parabolicSuperjet1_def (Ω : Set (EuclideanSpace ℝ ι)) (I : Set ℝ)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    parabolicSuperjet1 Ω I u x₀ t₀ =
      {apX | (fun _ : Fin 1 ↦ apX.1, apX.2.1, apX.2.2) ∈
        parabolicSuperjet Ω {t : Fin 1 → ℝ | t 0 ∈ I} (fun x t ↦ u x (t 0)) x₀ (fun _ ↦ t₀)} := by
  rw [parabolicSuperjet1]

/-- Exact equivalence between `parabolicSuperjet1` and multi-time `parabolicSuperjet` on `Fin 1`. -/
theorem mem_parabolicSuperjet1_iff_fin1 {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ}
    {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSuperjet1 Ω I u x₀ t₀ ↔
      (fun _ : Fin 1 ↦ a, p, X) ∈
        parabolicSuperjet Ω {t : Fin 1 → ℝ | t 0 ∈ I} (fun x t ↦ u x (t 0)) x₀ (fun _ ↦ t₀) := by
  rw [parabolicSuperjet1_def]; rfl

theorem mem_parabolicSuperjet1_iff {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ}
    {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSuperjet1 Ω I u x₀ t₀ ↔
      X.IsSymm ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, ∀ t ∈ I, t ≤ t₀ → ‖x - x₀‖ < δ → t₀ - t < δ →
          u x t ≤ u x₀ t₀ + a * (t - t₀) + ⟪p, x - x₀⟫ +
            (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (X *ᵥ (x - x₀).ofLp)) +
            ε * ((t₀ - t) + ‖x - x₀‖ ^ 2) := by
  rw [mem_parabolicSuperjet1_iff_fin1, mem_parabolicSuperjet_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun ε _ ↦ exists_congr fun δ ↦
    and_congr_right fun _ ↦ ⟨fun h x hx t ht htle hdx hdt ↦ ?_, fun h x hx t ht htle hdx hdt ↦ ?_⟩
  · simpa [Fin.sum_univ_one] using
      h x hx (fun _ ↦ t) ht (fun _ ↦ htle) hdx (by simpa [Fin.sum_univ_one] using hdt)
  · simpa [Fin.sum_univ_one] using
      h x hx (t 0) ht (htle 0) hdx (by simpa [Fin.sum_univ_one] using hdt)

/-- The second-order matrix of a single-time parabolic superjet element is symmetric. -/
theorem isSymm_of_mem_parabolicSuperjet1 {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ}
    {X : Matrix ι ι ℝ} (h : (a, p, X) ∈ parabolicSuperjet1 Ω I u x₀ t₀) : X.IsSymm :=
  (mem_parabolicSuperjet1_iff.mp h).1

/-- Single-time one-sided parabolic subjet `𝒫^{2,-}_{Ω × I} u(x₀, t₀)`. -/
def parabolicSubjet1 (Ω : Set (EuclideanSpace ℝ ι)) (I : Set ℝ)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    Set (ℝ × EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {apX | (-apX.1, -apX.2.1, -apX.2.2) ∈ parabolicSuperjet1 Ω I (fun x t ↦ -u x t) x₀ t₀}

/-- Definitional unfolding of `TauCeti.PDE.parabolicSubjet1`. -/
theorem parabolicSubjet1_def (Ω : Set (EuclideanSpace ℝ ι)) (I : Set ℝ)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    parabolicSubjet1 Ω I u x₀ t₀ =
      {apX | (-apX.1, -apX.2.1, -apX.2.2) ∈ parabolicSuperjet1 Ω I (fun x t ↦ -u x t) x₀ t₀} := by
  rw [parabolicSubjet1]

/-- Duality between single-time parabolic subjets and superjets. -/
theorem mem_parabolicSubjet1_iff_neg {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ}
    {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSubjet1 Ω I u x₀ t₀ ↔
      (-a, -p, -X) ∈ parabolicSuperjet1 Ω I (fun x t ↦ -u x t) x₀ t₀ := by
  rw [parabolicSubjet1_def]; rfl

/-- Exact equivalence between `parabolicSubjet1` and multi-time `parabolicSubjet` on `Fin 1`. -/
theorem mem_parabolicSubjet1_iff_fin1 {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ}
    {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSubjet1 Ω I u x₀ t₀ ↔
      (fun _ : Fin 1 ↦ a, p, X) ∈
        parabolicSubjet Ω {t : Fin 1 → ℝ | t 0 ∈ I} (fun x t ↦ u x (t 0)) x₀ (fun _ ↦ t₀) := by
  rw [mem_parabolicSubjet1_iff_neg, mem_parabolicSuperjet1_iff_fin1, mem_parabolicSubjet_iff_neg]
  rfl

theorem mem_parabolicSubjet1_iff {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ}
    {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSubjet1 Ω I u x₀ t₀ ↔
      X.IsSymm ∧
        ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, ∀ t ∈ I, t ≤ t₀ → ‖x - x₀‖ < δ → t₀ - t < δ →
          u x₀ t₀ + a * (t - t₀) + ⟪p, x - x₀⟫ +
            (1 / 2 : ℝ) * ((x - x₀).ofLp ⬝ᵥ (X *ᵥ (x - x₀).ofLp)) -
            ε * ((t₀ - t) + ‖x - x₀‖ ^ 2) ≤ u x t := by
  rw [mem_parabolicSubjet1_iff_neg, mem_parabolicSuperjet1_iff]
  refine and_congr isSymm_neg_iff <| forall₂_congr fun ε _ ↦ exists_congr fun δ ↦
    and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ forall₂_congr fun t _ ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  simp only [neg_mul, inner_neg_left, Matrix.neg_mulVec, dotProduct_neg]
  constructor <;> intro h <;> linarith

/-- The second-order matrix of a single-time parabolic subjet element is symmetric. -/
theorem isSymm_of_mem_parabolicSubjet1 {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ}
    {X : Matrix ι ι ℝ} (h : (a, p, X) ∈ parabolicSubjet1 Ω I u x₀ t₀) : X.IsSymm :=
  (mem_parabolicSubjet1_iff.mp h).1

/-- Closure `𝒫̄^{2,+}_{Ω × I} u(x₀, t₀)` of the single-time one-sided parabolic superjet. -/
def parabolicSuperjet1Closure (Ω : Set (EuclideanSpace ℝ ι)) (I : Set ℝ)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    Set (ℝ × EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {apX | (fun _ : Fin 1 ↦ apX.1, apX.2.1, apX.2.2) ∈
    parabolicSuperjetClosure Ω {t : Fin 1 → ℝ | t 0 ∈ I} (fun x t ↦ u x (t 0)) x₀ (fun _ ↦ t₀)}

/-- Definitional unfolding of `TauCeti.PDE.parabolicSuperjet1Closure`. -/
theorem parabolicSuperjet1Closure_def (Ω : Set (EuclideanSpace ℝ ι)) (I : Set ℝ)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    parabolicSuperjet1Closure Ω I u x₀ t₀ =
      {apX | (fun _ : Fin 1 ↦ apX.1, apX.2.1, apX.2.2) ∈
        parabolicSuperjetClosure Ω {t : Fin 1 → ℝ | t 0 ∈ I}
          (fun x t ↦ u x (t 0)) x₀ (fun _ ↦ t₀)} := by
  rw [parabolicSuperjet1Closure]

/-- Exact equivalence between `parabolicSuperjet1Closure` and `parabolicSuperjetClosure` on
`Fin 1`. -/
theorem mem_parabolicSuperjet1Closure_iff_fin1 {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ}
    {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSuperjet1Closure Ω I u x₀ t₀ ↔
      (fun _ : Fin 1 ↦ a, p, X) ∈
        parabolicSuperjetClosure Ω {t : Fin 1 → ℝ | t 0 ∈ I}
          (fun x t ↦ u x (t 0)) x₀ (fun _ ↦ t₀) := by
  rw [parabolicSuperjet1Closure_def]; rfl

@[grind =]
theorem mem_parabolicSuperjet1Closure_iff {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ}
    {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSuperjet1Closure Ω I u x₀ t₀ ↔
      X.IsSymm ∧
        ∃ (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ → ℝ)
          (aSeq : ℕ → ℝ) (pSeq : ℕ → EuclideanSpace ℝ ι) (XSeq : ℕ → Matrix ι ι ℝ),
          (∀ n, x n ∈ Ω) ∧ (∀ n, t n ∈ I) ∧ (∀ n, t n ≤ t₀) ∧
          (∀ n, (aSeq n, pSeq n, XSeq n) ∈ parabolicSuperjet1 Ω I u (x n) (t n)) ∧
          Tendsto x atTop (𝓝 x₀) ∧ Tendsto t atTop (𝓝 t₀) ∧
          Tendsto (fun n ↦ u (x n) (t n)) atTop (𝓝 (u x₀ t₀)) ∧
          Tendsto aSeq atTop (𝓝 a) ∧ Tendsto pSeq atTop (𝓝 p) ∧ Tendsto XSeq atTop (𝓝 X) := by
  rw [mem_parabolicSuperjet1Closure_iff_fin1, mem_parabolicSuperjetClosure_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨x, t, aSeq, pSeq, XSeq, hxΩ, htI, htle, hjet, hx, ht, hu, ha, hp, hX⟩
    refine ⟨x, fun n ↦ t n 0, fun n ↦ aSeq n 0, pSeq, XSeq, hxΩ, htI, fun n ↦ htle n 0,
      fun n ↦ ?_, hx, (tendsto_pi_nhds.mp ht) 0, hu, (tendsto_pi_nhds.mp ha) 0, hp, hX⟩
    rw [mem_parabolicSuperjet1_iff_fin1]
    have haeq : (fun _ : Fin 1 ↦ aSeq n 0) = aSeq n := by ext i; fin_cases i; rfl
    have hteq : (fun _ : Fin 1 ↦ t n 0) = t n := by ext i; fin_cases i; rfl
    rw [haeq, hteq]; exact hjet n
  · rintro ⟨x, t, aSeq, pSeq, XSeq, hxΩ, htI, htle, hjet, hx, ht, hu, ha, hp, hX⟩
    exact ⟨x, fun n _ ↦ t n, fun n _ ↦ aSeq n, pSeq, XSeq, hxΩ, htI, fun n _ ↦ htle n,
      fun n ↦ mem_parabolicSuperjet1_iff_fin1.mp (hjet n), hx,
      tendsto_pi_nhds.mpr fun _ ↦ ht, hu, tendsto_pi_nhds.mpr fun _ ↦ ha, hp, hX⟩

/-- The second-order matrix of a single-time parabolic superjet closure element is symmetric. -/
theorem isSymm_of_mem_parabolicSuperjet1Closure {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ}
    {X : Matrix ι ι ℝ} (h : (a, p, X) ∈ parabolicSuperjet1Closure Ω I u x₀ t₀) : X.IsSymm :=
  (mem_parabolicSuperjet1Closure_iff.mp h).1

/-- Closure `𝒫̄^{2,-}_{Ω × I} u(x₀, t₀)` of the single-time one-sided parabolic subjet. -/
def parabolicSubjet1Closure (Ω : Set (EuclideanSpace ℝ ι)) (I : Set ℝ)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    Set (ℝ × EuclideanSpace ℝ ι × Matrix ι ι ℝ) :=
  {apX | (-apX.1, -apX.2.1, -apX.2.2) ∈ parabolicSuperjet1Closure Ω I (fun x t ↦ -u x t) x₀ t₀}

/-- Definitional unfolding of `TauCeti.PDE.parabolicSubjet1Closure`. -/
theorem parabolicSubjet1Closure_def (Ω : Set (EuclideanSpace ℝ ι)) (I : Set ℝ)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    parabolicSubjet1Closure Ω I u x₀ t₀ =
      {apX |
        (-apX.1, -apX.2.1, -apX.2.2) ∈ parabolicSuperjet1Closure Ω I (fun x t ↦ -u x t) x₀ t₀} := by
  rw [parabolicSubjet1Closure]

/-- Duality between single-time parabolic subjet closures and superjet closures. -/
theorem mem_parabolicSubjet1Closure_iff_neg {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ}
    {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSubjet1Closure Ω I u x₀ t₀ ↔
      (-a, -p, -X) ∈ parabolicSuperjet1Closure Ω I (fun x t ↦ -u x t) x₀ t₀ := by
  rw [parabolicSubjet1Closure_def]; rfl

/-- Exact equivalence between `parabolicSubjet1Closure` and `parabolicSubjetClosure` on `Fin 1`. -/
theorem mem_parabolicSubjet1Closure_iff_fin1 {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ}
    {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSubjet1Closure Ω I u x₀ t₀ ↔
      (fun _ : Fin 1 ↦ a, p, X) ∈
        parabolicSubjetClosure Ω {t : Fin 1 → ℝ | t 0 ∈ I}
          (fun x t ↦ u x (t 0)) x₀ (fun _ ↦ t₀) := by
  rw [mem_parabolicSubjet1Closure_iff_neg, mem_parabolicSuperjet1Closure_iff_fin1,
    mem_parabolicSubjetClosure_iff_neg]
  rfl

@[grind =]
theorem mem_parabolicSubjet1Closure_iff {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ}
    {X : Matrix ι ι ℝ} :
    (a, p, X) ∈ parabolicSubjet1Closure Ω I u x₀ t₀ ↔
      X.IsSymm ∧
        ∃ (x : ℕ → EuclideanSpace ℝ ι) (t : ℕ → ℝ)
          (aSeq : ℕ → ℝ) (pSeq : ℕ → EuclideanSpace ℝ ι) (XSeq : ℕ → Matrix ι ι ℝ),
          (∀ n, x n ∈ Ω) ∧ (∀ n, t n ∈ I) ∧ (∀ n, t n ≤ t₀) ∧
          (∀ n, (aSeq n, pSeq n, XSeq n) ∈ parabolicSubjet1 Ω I u (x n) (t n)) ∧
          Tendsto x atTop (𝓝 x₀) ∧ Tendsto t atTop (𝓝 t₀) ∧
          Tendsto (fun n ↦ u (x n) (t n)) atTop (𝓝 (u x₀ t₀)) ∧
          Tendsto aSeq atTop (𝓝 a) ∧ Tendsto pSeq atTop (𝓝 p) ∧ Tendsto XSeq atTop (𝓝 X) := by
  rw [mem_parabolicSubjet1Closure_iff_neg, mem_parabolicSuperjet1Closure_iff]
  constructor
  · rintro ⟨hX, x, t, aSeq, pSeq, XSeq, hxΩ, htI, htle, hjet, hx, ht, hu, ha, hp, hXlim⟩
    exact ⟨isSymm_neg_iff.mp hX, x, t, fun n ↦ -aSeq n, fun n ↦ -pSeq n, fun n ↦ -XSeq n,
      hxΩ, htI, htle, fun n ↦ mem_parabolicSubjet1_iff_neg.mpr (by simpa using hjet n),
      hx, ht, by simpa using hu.neg, by simpa using ha.neg,
      by simpa using hp.neg, by simpa using hXlim.neg⟩
  · rintro ⟨hX, x, t, aSeq, pSeq, XSeq, hxΩ, htI, htle, hjet, hx, ht, hu, ha, hp, hXlim⟩
    exact ⟨isSymm_neg_iff.mpr hX, x, t, fun n ↦ -aSeq n, fun n ↦ -pSeq n, fun n ↦ -XSeq n,
      hxΩ, htI, htle, fun n ↦ mem_parabolicSubjet1_iff_neg.mp (hjet n),
      hx, ht, hu.neg, ha.neg, hp.neg, hXlim.neg⟩

/-- The second-order matrix of a single-time parabolic subjet closure element is symmetric. -/
theorem isSymm_of_mem_parabolicSubjet1Closure {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ}
    {X : Matrix ι ι ℝ} (h : (a, p, X) ∈ parabolicSubjet1Closure Ω I u x₀ t₀) : X.IsSymm :=
  (mem_parabolicSubjet1Closure_iff.mp h).1

/-- Restricting a single-time parabolic superjet element at `t₀ ∈ I` to the spatial slice `t = t₀`
yields an elliptic superjet element. -/
theorem mem_ellipticSuperjet_of_mem_parabolicSuperjet1 {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ}
    {X : Matrix ι ι ℝ} (ht₀ : t₀ ∈ I) (h : (a, p, X) ∈ parabolicSuperjet1 Ω I u x₀ t₀) :
    (p, X) ∈ ellipticSuperjet Ω (fun x ↦ u x t₀) x₀ :=
  mem_ellipticSuperjet_of_mem_parabolicSuperjet (t₀ := fun _ : Fin 1 ↦ t₀) ht₀
    (mem_parabolicSuperjet1_iff_fin1.mp h)

/-- Restricting a single-time parabolic subjet element at `t₀ ∈ I` to the spatial slice `t = t₀`
yields an elliptic subjet element. -/
theorem mem_ellipticSubjet_of_mem_parabolicSubjet1 {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ}
    {X : Matrix ι ι ℝ} (ht₀ : t₀ ∈ I) (h : (a, p, X) ∈ parabolicSubjet1 Ω I u x₀ t₀) :
    (p, X) ∈ ellipticSubjet Ω (fun x ↦ u x t₀) x₀ :=
  mem_ellipticSubjet_iff_neg.mpr <|
    mem_ellipticSuperjet_of_mem_parabolicSuperjet1 ht₀ (mem_parabolicSubjet1_iff_neg.mp h)

/-- Domain monotonicity of `parabolicSuperjet1`. -/
theorem parabolicSuperjet1_mono {Ω Ω' : Set (EuclideanSpace ℝ ι)} {I I' : Set ℝ}
    (hΩ : Ω' ⊆ Ω) (hI : I' ⊆ I) (u : EuclideanSpace ℝ ι → ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    parabolicSuperjet1 Ω I u x₀ t₀ ⊆ parabolicSuperjet1 Ω' I' u x₀ t₀ := by
  rintro ⟨a, p, X⟩ h
  rw [mem_parabolicSuperjet1_iff_fin1] at h ⊢
  exact parabolicSuperjet_mono hΩ (fun t ht ↦ hI ht) _ x₀ _ h

/-- Domain monotonicity of `parabolicSubjet1`. -/
theorem parabolicSubjet1_mono {Ω Ω' : Set (EuclideanSpace ℝ ι)} {I I' : Set ℝ}
    (hΩ : Ω' ⊆ Ω) (hI : I' ⊆ I) (u : EuclideanSpace ℝ ι → ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    parabolicSubjet1 Ω I u x₀ t₀ ⊆ parabolicSubjet1 Ω' I' u x₀ t₀ := by
  rintro ⟨a, p, X⟩ h
  exact mem_parabolicSubjet1_iff_neg.mpr
    (parabolicSuperjet1_mono hΩ hI (fun x t ↦ -u x t) x₀ t₀ (mem_parabolicSubjet1_iff_neg.mp h))

/-- Locality of `parabolicSuperjet1`. -/
theorem parabolicSuperjet1_congr_nhds {Ω Ω' : Set (EuclideanSpace ℝ ι)} {I I' : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ : EuclideanSpace ℝ ι} {t₀ r : ℝ} (hr : 0 < r)
    (hΩ : Ω ∩ Metric.ball x₀ r = Ω' ∩ Metric.ball x₀ r)
    (hI : I ∩ {t | t ≤ t₀ ∧ t₀ - t < r} = I' ∩ {t | t ≤ t₀ ∧ t₀ - t < r}) :
    parabolicSuperjet1 Ω I u x₀ t₀ = parabolicSuperjet1 Ω' I' u x₀ t₀ := by
  ext ⟨a, p, X⟩
  simp only [mem_parabolicSuperjet1_iff_fin1]
  have hS : {t : Fin 1 → ℝ | t 0 ∈ I} ∩ {t | (∀ i, t i ≤ t₀) ∧ (∑ i, (t₀ - t i)) < r} =
      {t : Fin 1 → ℝ | t 0 ∈ I'} ∩ {t | (∀ i, t i ≤ t₀) ∧ (∑ i, (t₀ - t i)) < r} := by
    ext t
    have hmem : t 0 ∈ I ∩ {s | s ≤ t₀ ∧ t₀ - s < r} ↔ t 0 ∈ I' ∩ {s | s ≤ t₀ ∧ t₀ - s < r} := by
      rw [hI]
    simpa [Fin.forall_fin_one, Fin.sum_univ_one] using hmem
  rw [parabolicSuperjet_congr_nhds hr hΩ hS]

/-- Locality of `parabolicSubjet1`. -/
theorem parabolicSubjet1_congr_nhds {Ω Ω' : Set (EuclideanSpace ℝ ι)} {I I' : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ : EuclideanSpace ℝ ι} {t₀ r : ℝ} (hr : 0 < r)
    (hΩ : Ω ∩ Metric.ball x₀ r = Ω' ∩ Metric.ball x₀ r)
    (hI : I ∩ {t | t ≤ t₀ ∧ t₀ - t < r} = I' ∩ {t | t ≤ t₀ ∧ t₀ - t < r}) :
    parabolicSubjet1 Ω I u x₀ t₀ = parabolicSubjet1 Ω' I' u x₀ t₀ := by
  ext ⟨a, p, X⟩
  simp only [mem_parabolicSubjet1_iff_neg, parabolicSuperjet1_congr_nhds hr hΩ hI]

/-- Every single-time parabolic superjet element at `(x₀, t₀) ∈ Ω × I` lies in the closure. -/
theorem mem_parabolicSuperjet1Closure_of_mem {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ} {X : Matrix ι ι ℝ}
    (hx₀ : x₀ ∈ Ω) (ht₀ : t₀ ∈ I) (h : (a, p, X) ∈ parabolicSuperjet1 Ω I u x₀ t₀) :
    (a, p, X) ∈ parabolicSuperjet1Closure Ω I u x₀ t₀ :=
  mem_parabolicSuperjet1Closure_iff_fin1.mpr
    (mem_parabolicSuperjetClosure_of_mem hx₀ ht₀ (mem_parabolicSuperjet1_iff_fin1.mp h))

/-- Every single-time parabolic subjet element at `(x₀, t₀) ∈ Ω × I` lies in the closure. -/
theorem mem_parabolicSubjet1Closure_of_mem {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ} {X : Matrix ι ι ℝ}
    (hx₀ : x₀ ∈ Ω) (ht₀ : t₀ ∈ I) (h : (a, p, X) ∈ parabolicSubjet1 Ω I u x₀ t₀) :
    (a, p, X) ∈ parabolicSubjet1Closure Ω I u x₀ t₀ :=
  mem_parabolicSubjet1Closure_iff_neg.mpr
    (mem_parabolicSuperjet1Closure_of_mem hx₀ ht₀ (mem_parabolicSubjet1_iff_neg.mp h))

/-- Closedness of `parabolicSuperjet1Closure` under one-sided limits `t_k ≤ t₀`. -/
theorem mem_parabolicSuperjet1Closure_of_tendsto {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ} {X : Matrix ι ι ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ ι} {tSeq : ℕ → ℝ}
    {aSeq : ℕ → ℝ} {pSeq : ℕ → EuclideanSpace ℝ ι} {XSeq : ℕ → Matrix ι ι ℝ}
    (htle : ∀ k, tSeq k ≤ t₀)
    (hjet : ∀ k, (aSeq k, pSeq k, XSeq k) ∈ parabolicSuperjet1Closure Ω I u (xSeq k) (tSeq k))
    (hx : Tendsto xSeq atTop (𝓝 x₀)) (ht : Tendsto tSeq atTop (𝓝 t₀))
    (hu : Tendsto (fun k ↦ u (xSeq k) (tSeq k)) atTop (𝓝 (u x₀ t₀)))
    (ha : Tendsto aSeq atTop (𝓝 a)) (hp : Tendsto pSeq atTop (𝓝 p))
    (hX : Tendsto XSeq atTop (𝓝 X)) :
    (a, p, X) ∈ parabolicSuperjet1Closure Ω I u x₀ t₀ :=
  mem_parabolicSuperjet1Closure_iff_fin1.mpr <|
    mem_parabolicSuperjetClosure_of_tendsto (fun k _ ↦ htle k)
      (fun k ↦ mem_parabolicSuperjet1Closure_iff_fin1.mp (hjet k))
      hx (tendsto_pi_nhds.mpr fun _ ↦ ht) hu (tendsto_pi_nhds.mpr fun _ ↦ ha) hp hX

/-- Closedness of `parabolicSubjet1Closure` under one-sided limits `t_k ≤ t₀`. -/
theorem mem_parabolicSubjet1Closure_of_tendsto {Ω : Set (EuclideanSpace ℝ ι)} {I : Set ℝ}
    {u : EuclideanSpace ℝ ι → ℝ → ℝ} {x₀ p : EuclideanSpace ℝ ι} {t₀ a : ℝ} {X : Matrix ι ι ℝ}
    {xSeq : ℕ → EuclideanSpace ℝ ι} {tSeq : ℕ → ℝ}
    {aSeq : ℕ → ℝ} {pSeq : ℕ → EuclideanSpace ℝ ι} {XSeq : ℕ → Matrix ι ι ℝ}
    (htle : ∀ k, tSeq k ≤ t₀)
    (hjet : ∀ k, (aSeq k, pSeq k, XSeq k) ∈ parabolicSubjet1Closure Ω I u (xSeq k) (tSeq k))
    (hx : Tendsto xSeq atTop (𝓝 x₀)) (ht : Tendsto tSeq atTop (𝓝 t₀))
    (hu : Tendsto (fun k ↦ u (xSeq k) (tSeq k)) atTop (𝓝 (u x₀ t₀)))
    (ha : Tendsto aSeq atTop (𝓝 a)) (hp : Tendsto pSeq atTop (𝓝 p))
    (hX : Tendsto XSeq atTop (𝓝 X)) :
    (a, p, X) ∈ parabolicSubjet1Closure Ω I u x₀ t₀ :=
  mem_parabolicSubjet1Closure_iff_neg.mpr <|
    mem_parabolicSuperjet1Closure_of_tendsto htle
      (fun k ↦ mem_parabolicSubjet1Closure_iff_neg.mp (hjet k))
      hx ht hu.neg ha.neg hp.neg hX.neg

@[simp]
theorem parabolicSuperjet1_add_const (Ω : Set (EuclideanSpace ℝ ι)) (I : Set ℝ)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (c : ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    parabolicSuperjet1 Ω I (fun x t ↦ u x t + c) x₀ t₀ = parabolicSuperjet1 Ω I u x₀ t₀ := by
  ext ⟨a, p, X⟩
  simp only [mem_parabolicSuperjet1_iff_fin1, parabolicSuperjet_add_const]

@[simp]
theorem parabolicSubjet1_add_const (Ω : Set (EuclideanSpace ℝ ι)) (I : Set ℝ)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (c : ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    parabolicSubjet1 Ω I (fun x t ↦ u x t + c) x₀ t₀ = parabolicSubjet1 Ω I u x₀ t₀ := by
  ext ⟨a, p, X⟩
  simp only [mem_parabolicSubjet1_iff_fin1, parabolicSubjet_add_const]

@[simp]
theorem parabolicSuperjet1Closure_add_const (Ω : Set (EuclideanSpace ℝ ι)) (I : Set ℝ)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (c : ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    parabolicSuperjet1Closure Ω I (fun x t ↦ u x t + c) x₀ t₀ =
      parabolicSuperjet1Closure Ω I u x₀ t₀ := by
  ext ⟨a, p, X⟩
  simp only [mem_parabolicSuperjet1Closure_iff_fin1, parabolicSuperjetClosure_add_const]

@[simp]
theorem parabolicSubjet1Closure_add_const (Ω : Set (EuclideanSpace ℝ ι)) (I : Set ℝ)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (c : ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    parabolicSubjet1Closure Ω I (fun x t ↦ u x t + c) x₀ t₀ =
      parabolicSubjet1Closure Ω I u x₀ t₀ := by
  ext ⟨a, p, X⟩
  simp only [mem_parabolicSubjet1Closure_iff_fin1, parabolicSubjetClosure_add_const]

@[simp]
theorem parabolicSuperjet1Closure_empty_left (I : Set ℝ)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    parabolicSuperjet1Closure ∅ I u x₀ t₀ = ∅ := by
  ext ⟨a, p, X⟩; simp [mem_parabolicSuperjet1Closure_iff_fin1]

@[simp]
theorem parabolicSuperjet1Closure_empty_right (Ω : Set (EuclideanSpace ℝ ι))
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    parabolicSuperjet1Closure Ω ∅ u x₀ t₀ = ∅ := by
  ext ⟨a, p, X⟩; simp [mem_parabolicSuperjet1Closure_iff_fin1]

@[simp]
theorem parabolicSubjet1Closure_empty_left (I : Set ℝ)
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    parabolicSubjet1Closure ∅ I u x₀ t₀ = ∅ := by
  ext ⟨a, p, X⟩; simp [mem_parabolicSubjet1Closure_iff_neg]

@[simp]
theorem parabolicSubjet1Closure_empty_right (Ω : Set (EuclideanSpace ℝ ι))
    (u : EuclideanSpace ℝ ι → ℝ → ℝ) (x₀ : EuclideanSpace ℝ ι) (t₀ : ℝ) :
    parabolicSubjet1Closure Ω ∅ u x₀ t₀ = ∅ := by
  ext ⟨a, p, X⟩; simp [mem_parabolicSubjet1Closure_iff_neg]

end SingleTimeParabolicSemijet

/-! ### Non-vacuity and non-tautology witnesses on `ℝ²` -/

section SemijetWitnesses

private lemma inner_nonpos_of_mem_ellipticSuperjet_zero {ι : Type*} [Fintype ι]
    {y p v : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} (hv : ‖v‖ = 1)
    (h : (p, X) ∈ ellipticSuperjet Set.univ (fun _ ↦ (0 : ℝ)) y) :
    ⟪p, v⟫ ≤ 0 := by
  by_contra hpos
  push Not at hpos
  obtain ⟨δ, hδ, hle⟩ := (mem_ellipticSuperjet_iff.mp h).2 1 zero_lt_one
  let qv : ℝ := v.ofLp ⬝ᵥ (X *ᵥ v.ofLp)
  let s : ℝ := min (δ / 2) (⟪p, v⟫ / (|qv| + 3))
  have hs_pos : 0 < s := lt_min (half_pos hδ) (div_pos hpos (by positivity))
  have hs_lt : s < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hs_le : s * (|qv| + 3) ≤ ⟪p, v⟫ := by
    have hden : (0 : ℝ) < |qv| + 3 := by positivity
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hden.le).trans
      (by rw [div_mul_cancel₀ _ hden.ne'])
  have hnorm : ‖(y - s • v) - y‖ = s := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs_pos.le, hv, mul_one]
  have hineq := hle (y - s • v) trivial (by rwa [hnorm])
  have hinner : ⟪p, (y - s • v) - y⟫ = -(s * ⟪p, v⟫) := by
    rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right]
  have hquad : ((y - s • v) - y).ofLp ⬝ᵥ (X *ᵥ ((y - s • v) - y).ofLp) = s ^ 2 * qv := by
    rw [sub_sub_cancel_left]
    simp only [WithLp.ofLp_neg, WithLp.ofLp_smul, Matrix.mulVec_neg, Matrix.mulVec_smul,
      dotProduct_neg, neg_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  rw [hnorm, hinner, hquad] at hineq
  have h1 : (1 / 2 : ℝ) * qv + 1 < |qv| + 3 := by linarith [le_abs_self qv, abs_nonneg qv]
  have h2 : s ^ 2 * ((1 / 2 : ℝ) * qv + 1) < s ^ 2 * (|qv| + 3) :=
    mul_lt_mul_of_pos_left h1 (sq_pos_of_pos hs_pos)
  have h3 : s ^ 2 * (|qv| + 3) ≤ s * ⟪p, v⟫ := by
    calc s ^ 2 * (|qv| + 3) = s * (s * (|qv| + 3)) := by ring
      _ ≤ s * ⟪p, v⟫ := mul_le_mul_of_nonneg_left hs_le hs_pos.le
  linarith

private lemma inner_eq_zero_of_mem_ellipticSuperjet_zero {ι : Type*} [Fintype ι]
    {y p v : EuclideanSpace ℝ ι} {X : Matrix ι ι ℝ} (hv : ‖v‖ = 1)
    (h : (p, X) ∈ ellipticSuperjet Set.univ (fun _ ↦ (0 : ℝ)) y) :
    ⟪p, v⟫ = 0 := by
  have h1 := inner_nonpos_of_mem_ellipticSuperjet_zero (v := v) hv h
  have h2 := inner_nonpos_of_mem_ellipticSuperjet_zero (v := -v) (by simpa [norm_neg] using hv) h
  rw [inner_neg_right] at h2
  linarith

private lemma norm_single_zero_fin2 :
    ‖(EuclideanSpace.single (0 : Fin 2) (1 : ℝ))‖ = 1 := by
  simp

private lemma parabolicSemijets_witness_aux {κ : Type*} [Fintype κ] :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let a₀ : κ → ℝ := fun _ ↦ 1
    let u : EuclideanSpace ℝ (Fin 2) → (κ → ℝ) → ℝ := fun x t ↦ (∑ i, t i) + ⟪e₀, x⟫
    (a₀, e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ parabolicSuperjet Set.univ Set.univ u 0 0 ∧
    (a₀, e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ parabolicSubjet Set.univ Set.univ u 0 0 ∧
    (a₀, e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ parabolicSuperjetClosure Set.univ Set.univ u 0 0 ∧
    (a₀, e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ parabolicSubjetClosure Set.univ Set.univ u 0 0 ∧
    ((0 : κ → ℝ), e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∉
      parabolicSuperjetClosure Set.univ Set.univ (fun _ _ ↦ 0) 0 0 ∧
    ((0 : κ → ℝ), e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∉
      parabolicSubjetClosure Set.univ Set.univ (fun _ _ ↦ 0) 0 0 := by
  intro e₀ a₀ u
  have hsup : (a₀, e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
      parabolicSuperjet Set.univ Set.univ u 0 0 := by
    rw [mem_parabolicSuperjet_iff]
    refine ⟨Matrix.isSymm_zero, fun ε hε ↦ ⟨1, zero_lt_one, fun x _ t _ htle _ _ ↦ ?_⟩⟩
    have hnonneg : 0 ≤ (∑ i, ((0 : κ → ℝ) i - t i)) + ‖x - 0‖ ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (htle i)) (sq_nonneg _)
    simp only [u, a₀, Pi.zero_apply, Finset.sum_const_zero, inner_zero_right, add_zero, sub_zero,
      one_mul, zero_add, Matrix.zero_mulVec, dotProduct_zero, mul_zero]
    exact le_add_of_nonneg_right (mul_nonneg hε.le (by simpa using hnonneg))
  have hsub : (a₀, e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
      parabolicSubjet Set.univ Set.univ u 0 0 := by
    rw [mem_parabolicSubjet_iff]
    refine ⟨Matrix.isSymm_zero, fun ε hε ↦ ⟨1, zero_lt_one, fun x _ t _ htle _ _ ↦ ?_⟩⟩
    have hnonneg : 0 ≤ (∑ i, ((0 : κ → ℝ) i - t i)) + ‖x - 0‖ ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (htle i)) (sq_nonneg _)
    simp only [u, a₀, Pi.zero_apply, Finset.sum_const_zero, inner_zero_right, add_zero, sub_zero,
      one_mul, zero_add, Matrix.zero_mulVec, dotProduct_zero, mul_zero]
    exact sub_le_self _ (mul_nonneg hε.le (by simpa using hnonneg))
  have he₀_inner : ⟪e₀, e₀⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_single_zero_fin2, one_pow]
  have hcl : ∀ (p : EuclideanSpace ℝ (Fin 2)),
      ((0 : κ → ℝ), p, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈
        parabolicSuperjetClosure Set.univ Set.univ (fun _ _ ↦ 0) 0 0 →
      ⟪p, e₀⟫ = 0 := by
    intro p h
    obtain ⟨_, xSeq, tSeq, aSeq, pSeq, XSeq, _, _, _, hjet, _, _, _, _, hp, _⟩ :=
      mem_parabolicSuperjetClosure_iff.mp h
    have hlim : Tendsto (fun n ↦ ⟪pSeq n, e₀⟫) atTop (𝓝 ⟪p, e₀⟫) := hp.inner tendsto_const_nhds
    have hzero : (fun n ↦ ⟪pSeq n, e₀⟫) = fun _ ↦ (0 : ℝ) := funext fun n ↦
      inner_eq_zero_of_mem_ellipticSuperjet_zero norm_single_zero_fin2
        (mem_ellipticSuperjet_of_mem_parabolicSuperjet trivial (hjet n))
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hcl_sub : ((0 : κ → ℝ), e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∉
      parabolicSubjetClosure Set.univ Set.univ (fun _ _ ↦ 0) 0 0 := by
    intro h
    have := hcl (-e₀) (by simpa using mem_parabolicSubjetClosure_iff_neg.mp h)
    rw [inner_neg_left, he₀_inner] at this
    linarith
  exact ⟨hsup, hsub, mem_parabolicSuperjetClosure_of_mem trivial trivial hsup,
    mem_parabolicSubjetClosure_of_mem trivial trivial hsub,
    fun h ↦ by linarith [hcl e₀ h, he₀_inner], hcl_sub⟩

/-- Non-vacuity and non-tautology witnesses for elliptic semijets and their closures on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_mem_and_not_mem_ellipticSemijets_fin2 :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪e₀, x⟫
    (e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ ellipticSuperjet Set.univ u 0 ∧
    (e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ ellipticSubjet Set.univ u 0 ∧
    (e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ ellipticSuperjetClosure Set.univ u 0 ∧
    (e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ ellipticSubjetClosure Set.univ u 0 ∧
    (e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∉ ellipticSuperjetClosure Set.univ (fun _ ↦ 0) 0 ∧
    (e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∉ ellipticSubjetClosure Set.univ (fun _ ↦ 0) 0 := by
  intro e₀ u
  obtain ⟨hsup0, hsub0, _, _, _, _⟩ := parabolicSemijets_witness_aux (κ := Fin 2)
  have hsup : (e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ ellipticSuperjet Set.univ u 0 := by
    simpa [u] using mem_ellipticSuperjet_of_mem_parabolicSuperjet trivial hsup0
  have hsub : (e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ ellipticSubjet Set.univ u 0 := by
    simpa [u] using mem_ellipticSubjet_of_mem_parabolicSubjet trivial hsub0
  have he₀_inner : ⟪e₀, e₀⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_single_zero_fin2, one_pow]
  have hcl : ∀ (p : EuclideanSpace ℝ (Fin 2)),
      (p, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ ellipticSuperjetClosure Set.univ (fun _ ↦ 0) 0 →
      ⟪p, e₀⟫ = 0 := by
    intro p h
    obtain ⟨_, xSeq, pSeq, XSeq, _, hjet, _, _, hp, _⟩ := mem_ellipticSuperjetClosure_iff.mp h
    have hlim : Tendsto (fun n ↦ ⟪pSeq n, e₀⟫) atTop (𝓝 ⟪p, e₀⟫) := hp.inner tendsto_const_nhds
    have hzero : (fun n ↦ ⟪pSeq n, e₀⟫) = fun _ ↦ (0 : ℝ) :=
      funext fun n ↦ inner_eq_zero_of_mem_ellipticSuperjet_zero norm_single_zero_fin2 (hjet n)
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hcl_sub :
      (e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∉ ellipticSubjetClosure Set.univ (fun _ ↦ 0) 0 := by
    intro h
    have hz : -(fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = fun _ ↦ 0 := by ext; simp
    have := hcl (-e₀) (by simpa [hz] using mem_ellipticSubjetClosure_iff_neg.mp h)
    rw [inner_neg_left, he₀_inner] at this
    linarith
  exact ⟨hsup, hsub, mem_ellipticSuperjetClosure_of_mem trivial hsup,
    mem_ellipticSubjetClosure_of_mem trivial hsub,
    fun h ↦ by linarith [hcl e₀ h, he₀_inner], hcl_sub⟩

/-- Non-vacuity and non-tautology witnesses for multi-time parabolic semijets and their closures on
`EuclideanSpace ℝ (Fin 2) × (Fin 2 → ℝ)`. -/
theorem exists_mem_and_not_mem_parabolicSemijets_fin2 :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let a₀ : Fin 2 → ℝ := fun _ ↦ 1
    let u : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ) → ℝ := fun x t ↦ (∑ i, t i) + ⟪e₀, x⟫
    (a₀, e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ parabolicSuperjet Set.univ Set.univ u 0 0 ∧
    (a₀, e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ parabolicSubjet Set.univ Set.univ u 0 0 ∧
    (a₀, e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ parabolicSuperjetClosure Set.univ Set.univ u 0 0 ∧
    (a₀, e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ parabolicSubjetClosure Set.univ Set.univ u 0 0 ∧
    ((0 : Fin 2 → ℝ), e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∉
      parabolicSuperjetClosure Set.univ Set.univ (fun _ _ ↦ 0) 0 0 ∧
    ((0 : Fin 2 → ℝ), e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∉
      parabolicSubjetClosure Set.univ Set.univ (fun _ _ ↦ 0) 0 0 :=
  parabolicSemijets_witness_aux (κ := Fin 2)

/-- Non-vacuity and non-tautology witnesses for single-time parabolic semijets and their closures on
`EuclideanSpace ℝ (Fin 2) × ℝ`. -/
theorem exists_mem_and_not_mem_parabolicSemijets1_fin2 :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x t ↦ t + ⟪e₀, x⟫
    (1, e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ parabolicSuperjet1 Set.univ Set.univ u 0 0 ∧
    (1, e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ parabolicSubjet1 Set.univ Set.univ u 0 0 ∧
    (1, e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ parabolicSuperjet1Closure Set.univ Set.univ u 0 0 ∧
    (1, e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∈ parabolicSubjet1Closure Set.univ Set.univ u 0 0 ∧
    (0, e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∉
      parabolicSuperjet1Closure Set.univ Set.univ (fun _ _ ↦ 0) 0 0 ∧
    (0, e₀, (0 : Matrix (Fin 2) (Fin 2) ℝ)) ∉
      parabolicSubjet1Closure Set.univ Set.univ (fun _ _ ↦ 0) 0 0 := by
  intro e₀ u
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := parabolicSemijets_witness_aux (κ := Fin 1)
  have hS : {t : Fin 1 → ℝ | t 0 ∈ (Set.univ : Set ℝ)} = Set.univ := by ext t; simp
  have h0 : (fun _ : Fin 1 ↦ (0 : ℝ)) = (0 : Fin 1 → ℝ) := rfl
  have hu : (fun x (t : Fin 1 → ℝ) ↦ u x (t 0)) = fun x t ↦ (∑ i, t i) + ⟪e₀, x⟫ := by
    ext x t; simp [u]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [mem_parabolicSuperjet1_iff_fin1, hS, h0, hu, e₀] using h1
  · simpa [mem_parabolicSubjet1_iff_fin1, hS, h0, hu, e₀] using h2
  · simpa [mem_parabolicSuperjet1Closure_iff_fin1, hS, h0, hu, e₀] using h3
  · simpa [mem_parabolicSubjet1Closure_iff_fin1, hS, h0, hu, e₀] using h4
  · simpa [mem_parabolicSuperjet1Closure_iff_fin1, hS, h0, e₀] using h5
  · simpa [mem_parabolicSubjet1Closure_iff_fin1, hS, h0, e₀] using h6

end SemijetWitnesses

end TauCeti.PDE
