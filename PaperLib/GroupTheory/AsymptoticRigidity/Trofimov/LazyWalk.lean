module

public import PaperLib.GroupTheory.AsymptoticRigidity.Trofimov.HarmonicSpace
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Lazy Random Walk, Følner Balls, and Almost-Harmonic Unit-Energy Functions

Under standard Lean axioms, discrete lazy random walk `P` and Laplacian `I - P` on a connected
locally finite
vertex-transitive infinite graph `G` with weakly polynomial volume growth, proving the existence
of finitely supported unit-Dirichlet-energy functions with arbitrarily small `‖(I - P) g‖₂²`.

## Main declarations

* `SimpleGraph.lazyStep`, `SimpleGraph.laplacianStep`, `SimpleGraph.dirichletEnergy`.
* `SimpleGraph.exists_almost_harmonic_unit_energy`: for every `δ > 0`, there exist `M : ℕ` and
  `g : V → ℝ` supported in `ballFinset hΔ M x₀` with unit Dirichlet energy on
  `ballFinset hΔ (M + 1) x₀` and `∑ x ∈ ballFinset hΔ (M + 1) x₀, (laplacianStep G D g x) ^ 2 < δ`.
-/

@[expose] public section

open Set Finset BigOperators Filter

namespace SimpleGraph

section LazyWalk

variable {V : Type*} {G : SimpleGraph V}

/-- One step of the lazy simple random walk on a `D`-regular locally finite graph `G`:
`(P f) x = (1 / 2) * f x + (1 / (2 * D)) * ∑_{y ~ x} f y`. -/
noncomputable def lazyStep (G : SimpleGraph V) [G.LocallyFinite] (D : ℕ) (f : V → ℝ) : V → ℝ :=
  fun x ↦ (1 / 2 : ℝ) * f x + (1 / (2 * (D : ℝ))) * ∑ y ∈ G.neighborFinset x, f y

/-- The lazy discrete Laplacian `((I - P) f) x = f x - (P f) x`. -/
noncomputable def laplacianStep (G : SimpleGraph V) [G.LocallyFinite] (D : ℕ) (f : V → ℝ) :
    V → ℝ :=
  fun x ↦ f x - lazyStep G D f x

/-- Discrete Dirichlet energy `∑_{x ∈ S} ∑_{y ~ x} (f x - f y)^2`. -/
def dirichletEnergy (G : SimpleGraph V) [G.LocallyFinite] (S : Finset V) (f : V → ℝ) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2

theorem dirichletEnergy_def [G.LocallyFinite] (S : Finset V) (f : V → ℝ) :
    dirichletEnergy G S f = ∑ x ∈ S, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 := rfl

@[simp]
theorem laplacianStep_apply [G.LocallyFinite] (D : ℕ) (f : V → ℝ) (x : V) :
    laplacianStep G D f x = f x - lazyStep G D f x := rfl

theorem laplacianStep_eq_avg_diff [G.LocallyFinite] {D : ℕ} (hD : 1 ≤ D)
    (hreg : ∀ x : V, G.degree x = D) (f : V → ℝ) (x : V) :
    laplacianStep G D f x =
      (1 / (2 * (D : ℝ))) * ∑ y ∈ G.neighborFinset x, (f x - f y) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard : ((G.neighborFinset x).card : ℝ) = (D : ℝ) := by
    rw [card_neighborFinset_eq_degree, hreg x]
  rw [laplacianStep, lazyStep, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard]
  field_simp [hDpos.ne']
  ring

theorem degree_pos_of_infinite_connected [G.LocallyFinite] [Infinite V] (hconn : G.Connected)
    (x : V) : 1 ≤ G.degree x := by
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset ({x} : Finset V)
  have hne : x ≠ y := fun h ↦ hy (Finset.mem_singleton.mpr h.symm)
  obtain ⟨p⟩ := hconn x y
  cases p with
  | nil => exact absurd rfl hne
  | cons huv _ =>
    rw [← card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨_, (mem_neighborFinset G x _).mpr huv⟩

theorem ballFinset_mono {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (x₀ : V) :
    ballFinset hΔ r₁ x₀ ⊆ ballFinset hΔ r₂ x₀ := by
  intro x hx
  rw [mem_ballFinset, mem_vertexMetricBall] at hx ⊢
  exact hx.trans (Nat.cast_le.mpr hr)

theorem neighbor_mem_ballFinset_succ {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    {M : ℕ} {x₀ x y : V} (hx : x ∈ ballFinset hΔ M x₀) (hadj : G.Adj x y) :
    y ∈ ballFinset hΔ (M + 1) x₀ := by
  rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
    ← (hconn x₀ x).coe_dist_eq_edist] at hx
  rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
    ← (hconn x₀ y).coe_dist_eq_edist]
  have hdx : G.dist x₀ x ≤ M := by exact_mod_cast hx
  have h1 : G.dist x y ≤ 1 := G.dist_le (Walk.cons hadj Walk.nil)
  exact Nat.cast_le.mpr ((hconn.dist_triangle (v := x)).trans (by omega))

theorem lazyStep_support [G.LocallyFinite] {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ)
    (hconn : G.Connected) (D M : ℕ) (x₀ : V) {f : V → ℝ}
    (hsupp : ∀ x, x ∉ ballFinset hΔ M x₀ → f x = 0) :
    ∀ x, x ∉ ballFinset hΔ (M + 1) x₀ → lazyStep G D f x = 0 := by
  intro x hx
  have hxM : x ∉ ballFinset hΔ M x₀ := fun h ↦ hx (ballFinset_mono hΔ (Nat.le_succ M) x₀ h)
  have hnb : ∀ y ∈ G.neighborFinset x, f y = 0 := by
    intro y hy
    refine hsupp y fun hyM ↦ hx ?_
    exact neighbor_mem_ballFinset_succ hΔ hconn hyM ((mem_neighborFinset G x y).mp hy).symm
  simp only [lazyStep, hsupp x hxM, mul_zero, zero_add]
  rw [Finset.sum_eq_zero hnb, mul_zero]

theorem laplacianStep_support [G.LocallyFinite] {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ)
    (hconn : G.Connected) (D M : ℕ) (x₀ : V) {f : V → ℝ}
    (hsupp : ∀ x, x ∉ ballFinset hΔ M x₀ → f x = 0) :
    ∀ x, x ∉ ballFinset hΔ (M + 1) x₀ → laplacianStep G D f x = 0 := by
  intro x hx
  have hxM : x ∉ ballFinset hΔ M x₀ := fun h ↦ hx (ballFinset_mono hΔ (Nat.le_succ M) x₀ h)
  rw [laplacianStep, hsupp x hxM, lazyStep_support hΔ hconn D M x₀ hsupp x hx, sub_self]

theorem lazyStep_iter_support [G.LocallyFinite] {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ)
    (hconn : G.Connected) (D M : ℕ) (x₀ : V) {f : V → ℝ}
    (hsupp : ∀ x, x ∉ ballFinset hΔ M x₀ → f x = 0) :
    ∀ t x, x ∉ ballFinset hΔ (M + t) x₀ → (lazyStep G D)^[t] f x = 0 := by
  intro t
  induction t with
  | zero => simpa using hsupp
  | succ t ih =>
    intro x hx
    rw [Function.iterate_succ_apply']
    exact lazyStep_support hΔ hconn D (M + t) x₀ ih x (by simpa [Nat.add_assoc] using hx)

theorem lazyStep_nonneg [G.LocallyFinite] (D : ℕ) {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) (x : V) :
    0 ≤ lazyStep G D f x := by
  unfold lazyStep
  have hfx : 0 ≤ f x := hf x
  have hsum : 0 ≤ ∑ y ∈ G.neighborFinset x, f y := Finset.sum_nonneg fun y _ ↦ hf y
  positivity

theorem lazyStep_iter_nonneg [G.LocallyFinite] (D : ℕ) {f : V → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∀ t x, 0 ≤ (lazyStep G D)^[t] f x := by
  intro t
  induction t with
  | zero => exact hf
  | succ t ih =>
    intro x
    rw [Function.iterate_succ_apply']
    exact lazyStep_nonneg D ih x

private lemma sum_adj_swap [G.LocallyFinite] {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ)
    (hconn : G.Connected) {M : ℕ} {x₀ : V} {S : Finset V}
    (hS : ballFinset hΔ (M + 1) x₀ ⊆ S) (F : V → V → ℝ)
    (hF : ∀ x y, G.Adj x y → F x y ≠ 0 → x ∈ ballFinset hΔ M x₀ ∨ y ∈ ballFinset hΔ M x₀) :
    ∑ x ∈ S, ∑ y ∈ G.neighborFinset x, F x y =
      ∑ x ∈ S, ∑ y ∈ G.neighborFinset x, F y x := by
  classical
  have h1 : ∀ x ∈ S, ∑ y ∈ G.neighborFinset x, F x y =
      ∑ y ∈ S, if G.Adj x y then F x y else 0 := by
    intro x _
    rw [← Finset.sum_filter]
    refine (Finset.sum_subset_zero_on_sdiff (s₁ := S.filter (G.Adj x)) (s₂ := G.neighborFinset x)
      (fun y hy ↦ (mem_neighborFinset G x y).mpr (Finset.mem_filter.mp hy).2)
      (fun y hy ↦ ?_) (fun _ _ ↦ rfl)).symm
    rcases Finset.mem_sdiff.mp hy with ⟨hyn, hynS⟩
    have hadj : G.Adj x y := (mem_neighborFinset G x y).mp hyn
    by_contra hne
    rcases hF x y hadj hne with hxM | hyM
    · exact hynS (Finset.mem_filter.mpr ⟨hS (neighbor_mem_ballFinset_succ hΔ hconn hxM hadj), hadj⟩)
    · exact hynS (Finset.mem_filter.mpr ⟨hS (ballFinset_mono hΔ (Nat.le_succ M) x₀ hyM), hadj⟩)
  have h2 : ∀ x ∈ S, ∑ y ∈ G.neighborFinset x, F y x =
      ∑ y ∈ S, if G.Adj x y then F y x else 0 := by
    intro x _
    rw [← Finset.sum_filter]
    refine (Finset.sum_subset_zero_on_sdiff (s₁ := S.filter (G.Adj x)) (s₂ := G.neighborFinset x)
      (fun y hy ↦ (mem_neighborFinset G x y).mpr (Finset.mem_filter.mp hy).2)
      (fun y hy ↦ ?_) (fun _ _ ↦ rfl)).symm
    rcases Finset.mem_sdiff.mp hy with ⟨hyn, hynS⟩
    have hadj : G.Adj x y := (mem_neighborFinset G x y).mp hyn
    by_contra hne
    rcases hF y x hadj.symm hne with hyM | hxM
    · exact hynS (Finset.mem_filter.mpr ⟨hS (ballFinset_mono hΔ (Nat.le_succ M) x₀ hyM), hadj⟩)
    · exact hynS (Finset.mem_filter.mpr ⟨hS (neighbor_mem_ballFinset_succ hΔ hconn hxM hadj), hadj⟩)
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hadj : G.Adj x y
  · simp [hadj, hadj.symm]
  · have hnsym : ¬ G.Adj y x := fun h ↦ hadj h.symm
    simp [hadj, hnsym]

theorem sum_lazyStep [G.LocallyFinite] {Δ D M : ℕ} (hΔ : G.HasBoundedDegree Δ)
    (hconn : G.Connected) (hD : 1 ≤ D) (hreg : ∀ x : V, G.degree x = D)
    {x₀ : V} {S : Finset V} (hS : ballFinset hΔ (M + 1) x₀ ⊆ S) {f : V → ℝ}
    (hsupp : ∀ x, x ∉ ballFinset hΔ M x₀ → f x = 0) :
    ∑ x ∈ S, lazyStep G D f x = ∑ x ∈ S, f x := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hswap : ∑ x ∈ S, ∑ y ∈ G.neighborFinset x, f y =
      ∑ x ∈ S, ∑ _ ∈ G.neighborFinset x, f x :=
    sum_adj_swap hΔ hconn hS (fun _ y ↦ f y) fun _ y _ hne ↦
      Or.inr (by by_contra h; exact hne (hsupp y h))
  have hdeg : ∑ x ∈ S, ∑ _ ∈ G.neighborFinset x, f x = (D : ℝ) * ∑ x ∈ S, f x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, hreg x]
  simp only [lazyStep, Finset.sum_add_distrib, ← Finset.mul_sum, hswap, hdeg]
  field_simp [hDpos.ne']
  ring

theorem sum_lazyStep_iter [G.LocallyFinite] {Δ D M : ℕ} (hΔ : G.HasBoundedDegree Δ)
    (hconn : G.Connected) (hD : 1 ≤ D) (hreg : ∀ x : V, G.degree x = D)
    {x₀ : V} {f : V → ℝ} (hsupp : ∀ x, x ∉ ballFinset hΔ M x₀ → f x = 0) :
    ∀ t, ∑ x ∈ ballFinset hΔ (M + t) x₀, (lazyStep G D)^[t] f x =
      ∑ x ∈ ballFinset hΔ M x₀, f x := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have hsupp_t := lazyStep_iter_support hΔ hconn D M x₀ hsupp t
    have hstep := sum_lazyStep hΔ hconn hD hreg (M := M + t) (x₀ := x₀)
      (S := ballFinset hΔ (M + (t + 1)) x₀)
      (ballFinset_mono hΔ (by omega) x₀) hsupp_t
    rw [Function.iterate_succ_apply']
    calc ∑ x ∈ ballFinset hΔ (M + (t + 1)) x₀, lazyStep G D ((lazyStep G D)^[t] f) x
        = ∑ x ∈ ballFinset hΔ (M + (t + 1)) x₀, (lazyStep G D)^[t] f x := hstep
      _ = ∑ x ∈ ballFinset hΔ (M + t) x₀, (lazyStep G D)^[t] f x := by
          refine (Finset.sum_subset (ballFinset_mono hΔ (by omega) x₀) fun x _ hx ↦
            hsupp_t x hx).symm
      _ = ∑ x ∈ ballFinset hΔ M x₀, f x := ih

theorem inner_lazyStep_symm [G.LocallyFinite] {Δ D M : ℕ} (hΔ : G.HasBoundedDegree Δ)
    (hconn : G.Connected) {x₀ : V} {S : Finset V} (hS : ballFinset hΔ (M + 1) x₀ ⊆ S)
    {f g : V → ℝ} (hf : ∀ x, x ∉ ballFinset hΔ M x₀ → f x = 0)
    (_hg : ∀ x, x ∉ ballFinset hΔ M x₀ → g x = 0) :
    ∑ x ∈ S, f x * lazyStep G D g x = ∑ x ∈ S, lazyStep G D f x * g x := by
  have hswap : ∑ x ∈ S, ∑ y ∈ G.neighborFinset x, f x * g y =
      ∑ x ∈ S, ∑ y ∈ G.neighborFinset x, f y * g x :=
    sum_adj_swap hΔ hconn hS (fun x y ↦ f x * g y) fun x _ _ hne ↦
      Or.inl (by by_contra h; exact hne (by simp [hf x h]))
  have hL : ∑ x ∈ S, f x * lazyStep G D g x =
      (1 / 2 : ℝ) * (∑ x ∈ S, f x * g x) +
        (1 / (2 * (D : ℝ))) * ∑ x ∈ S, ∑ y ∈ G.neighborFinset x, f x * g y := by
    simp only [lazyStep, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← mul_assoc, mul_comm (f x), mul_assoc, Finset.mul_sum]
  have hR : ∑ x ∈ S, lazyStep G D f x * g x =
      (1 / 2 : ℝ) * (∑ x ∈ S, f x * g x) +
        (1 / (2 * (D : ℝ))) * ∑ x ∈ S, ∑ y ∈ G.neighborFinset x, f y * g x := by
    simp only [lazyStep, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_assoc, Finset.sum_mul]
  rw [hL, hR, hswap]

theorem inner_laplacianStep_symm [G.LocallyFinite] {Δ D M : ℕ} (hΔ : G.HasBoundedDegree Δ)
    (hconn : G.Connected) {x₀ : V} {S : Finset V} (hS : ballFinset hΔ (M + 1) x₀ ⊆ S)
    {f g : V → ℝ} (hf : ∀ x, x ∉ ballFinset hΔ M x₀ → f x = 0)
    (hg : ∀ x, x ∉ ballFinset hΔ M x₀ → g x = 0) :
    ∑ x ∈ S, f x * laplacianStep G D g x = ∑ x ∈ S, laplacianStep G D f x * g x := by
  have hsym := inner_lazyStep_symm hΔ hconn hS hf hg (D := D)
  have h1 : ∀ x, f x * laplacianStep G D g x = f x * g x - f x * lazyStep G D g x :=
    fun x ↦ by rw [laplacianStep_apply, mul_sub]
  have h2 : ∀ x, laplacianStep G D f x * g x = f x * g x - lazyStep G D f x * g x :=
    fun x ↦ by rw [laplacianStep_apply, sub_mul]
  simp_rw [h1, h2, Finset.sum_sub_distrib, hsym]

theorem dirichletEnergy_eq_four_D_inner [G.LocallyFinite] {Δ D M : ℕ} (hΔ : G.HasBoundedDegree Δ)
    (hconn : G.Connected) (hD : 1 ≤ D) (hreg : ∀ x : V, G.degree x = D)
    {x₀ : V} {S : Finset V} (hS : ballFinset hΔ (M + 1) x₀ ⊆ S) {f : V → ℝ}
    (hsupp : ∀ x, x ∉ ballFinset hΔ M x₀ → f x = 0) :
    dirichletEnergy G S f = 4 * (D : ℝ) * ∑ x ∈ S, f x * laplacianStep G D f x := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hswap : ∑ x ∈ S, ∑ y ∈ G.neighborFinset x, f y ^ 2 =
      ∑ x ∈ S, ∑ _ ∈ G.neighborFinset x, f x ^ 2 :=
    sum_adj_swap hΔ hconn hS (fun _ y ↦ f y ^ 2) fun _ y _ hne ↦
      Or.inr (by by_contra h; exact hne (by simp [hsupp y h]))
  have hexp : dirichletEnergy G S f =
      2 * ∑ x ∈ S, ∑ y ∈ G.neighborFinset x, f x * (f x - f y) := by
    unfold dirichletEnergy
    have h1 : ∀ x, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 =
        (∑ _ ∈ G.neighborFinset x, f x ^ 2) -
          2 * (∑ y ∈ G.neighborFinset x, f x * f y) +
          ∑ y ∈ G.neighborFinset x, f y ^ 2 := by
      intro x
      calc ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2
          = ∑ y ∈ G.neighborFinset x, (f x ^ 2 - 2 * (f x * f y) + f y ^ 2) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ _ ∈ G.neighborFinset x, f x ^ 2) -
              (∑ y ∈ G.neighborFinset x, 2 * (f x * f y)) +
              ∑ y ∈ G.neighborFinset x, f y ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ _ ∈ G.neighborFinset x, f x ^ 2) -
              2 * (∑ y ∈ G.neighborFinset x, f x * f y) +
              ∑ y ∈ G.neighborFinset x, f y ^ 2 := by rw [← Finset.mul_sum]
    have h2 : ∀ x, ∑ y ∈ G.neighborFinset x, f x * (f x - f y) =
        (∑ _ ∈ G.neighborFinset x, f x ^ 2) - ∑ y ∈ G.neighborFinset x, f x * f y := by
      intro x
      calc ∑ y ∈ G.neighborFinset x, f x * (f x - f y)
          = ∑ y ∈ G.neighborFinset x, (f x ^ 2 - f x * f y) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := Finset.sum_sub_distrib _ _
    simp_rw [h1, h2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hswap]
    ring
  rw [hexp, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [laplacianStep_eq_avg_diff hD hreg f x, ← Finset.mul_sum]
  field_simp [hDpos.ne']
  ring

theorem sum_sq_laplacianStep_le [G.LocallyFinite] {Δ D M : ℕ} (hΔ : G.HasBoundedDegree Δ)
    (hconn : G.Connected) (hD : 1 ≤ D) (hreg : ∀ x : V, G.degree x = D)
    {x₀ : V} {S : Finset V} (hS : ballFinset hΔ (M + 1) x₀ ⊆ S) {f : V → ℝ}
    (hsupp : ∀ x, x ∉ ballFinset hΔ M x₀ → f x = 0) :
    ∑ x ∈ S, (laplacianStep G D f x) ^ 2 ≤ ∑ x ∈ S, f x * laplacianStep G D f x := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpt : ∀ x : V, (laplacianStep G D f x) ^ 2 ≤
      (1 / (4 * (D : ℝ))) * ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 := by
    intro x
    rw [laplacianStep_eq_avg_diff hD hreg f x, mul_pow]
    have hcs := sq_sum_le_card_mul_sum_sq (s := G.neighborFinset x) (f := fun y ↦ f x - f y)
    have hcard : ((G.neighborFinset x).card : ℝ) = (D : ℝ) := by
      rw [card_neighborFinset_eq_degree, hreg x]
    rw [hcard] at hcs
    have h1 := mul_le_mul_of_nonneg_left hcs (sq_nonneg (1 / (2 * (D : ℝ))))
    refine h1.trans (le_of_eq ?_)
    field_simp [hDpos.ne']
    ring
  calc ∑ x ∈ S, (laplacianStep G D f x) ^ 2
      ≤ ∑ x ∈ S, (1 / (4 * (D : ℝ))) * ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 :=
        Finset.sum_le_sum fun x _ ↦ hpt x
    _ = (1 / (4 * (D : ℝ))) * dirichletEnergy G S f := (Finset.mul_sum _ _ _).symm
    _ = ∑ x ∈ S, f x * laplacianStep G D f x := by
        rw [dirichletEnergy_eq_four_D_inner hΔ hconn hD hreg hS hsupp]
        field_simp [hDpos.ne']

theorem dirichletEnergy_le_four_D_sum_sq [G.LocallyFinite] {Δ D M : ℕ}
    (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected) (hreg : ∀ x : V, G.degree x = D)
    {x₀ : V} {S : Finset V} (hS : ballFinset hΔ (M + 1) x₀ ⊆ S) {f : V → ℝ}
    (hsupp : ∀ x, x ∉ ballFinset hΔ M x₀ → f x = 0) :
    dirichletEnergy G S f ≤ 4 * (D : ℝ) * ∑ x ∈ S, f x ^ 2 := by
  have hswap : ∑ x ∈ S, ∑ y ∈ G.neighborFinset x, f y ^ 2 =
      ∑ x ∈ S, ∑ _ ∈ G.neighborFinset x, f x ^ 2 :=
    sum_adj_swap hΔ hconn hS (fun _ y ↦ f y ^ 2) fun _ y _ hne ↦
      Or.inr (by by_contra h; exact hne (by simp [hsupp y h]))
  have hdeg : ∑ x ∈ S, ∑ _ ∈ G.neighborFinset x, f x ^ 2 = (D : ℝ) * ∑ x ∈ S, f x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, hreg x]
  calc dirichletEnergy G S f
      ≤ ∑ x ∈ S, ∑ y ∈ G.neighborFinset x, (2 * f x ^ 2 + 2 * f y ^ 2) :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ by
          nlinarith [sq_nonneg (f x + f y)]
    _ = 2 * (∑ x ∈ S, ∑ _ ∈ G.neighborFinset x, f x ^ 2) +
          2 * (∑ x ∈ S, ∑ y ∈ G.neighborFinset x, f y ^ 2) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 4 * (D : ℝ) * ∑ x ∈ S, f x ^ 2 := by rw [hswap, hdeg]; ring

private lemma l2_and_energy_step_bounds [G.LocallyFinite] {Δ D M : ℕ}
    (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected) (hD : 1 ≤ D)
    (hreg : ∀ x : V, G.degree x = D) {x₀ : V} {S : Finset V}
    (hS : ballFinset hΔ (M + 2) x₀ ⊆ S) {f : V → ℝ}
    (hsupp : ∀ x, x ∉ ballFinset hΔ M x₀ → f x = 0) :
    let a0 := ∑ x ∈ S, f x ^ 2
    let a1 := ∑ x ∈ S, (lazyStep G D f x) ^ 2
    let b0 := ∑ x ∈ S, f x * laplacianStep G D f x
    let b1 := ∑ x ∈ S, lazyStep G D f x * laplacianStep G D (lazyStep G D f) x
    let c0 := ∑ x ∈ S, (laplacianStep G D f x) ^ 2
    b0 ≤ a0 - a1 ∧ a0 - a1 ≤ 2 * b0 ∧ c0 ≤ b0 - b1 := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS1 : ballFinset hΔ (M + 1) x₀ ⊆ S := (ballFinset_mono hΔ (by omega) x₀).trans hS
  have hsupp_P : ∀ x, x ∉ ballFinset hΔ (M + 1) x₀ → lazyStep G D f x = 0 :=
    lazyStep_support hΔ hconn D M x₀ hsupp
  have hsupp_L : ∀ x, x ∉ ballFinset hΔ (M + 1) x₀ → laplacianStep G D f x = 0 :=
    laplacianStep_support hΔ hconn D M x₀ hsupp
  have ha_id : (∑ x ∈ S, f x ^ 2) - (∑ x ∈ S, (lazyStep G D f x) ^ 2) =
      2 * (∑ x ∈ S, f x * laplacianStep G D f x) - ∑ x ∈ S, (laplacianStep G D f x) ^ 2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [laplacianStep_apply]; ring
  have hc_le_b : ∑ x ∈ S, (laplacianStep G D f x) ^ 2 ≤
      ∑ x ∈ S, f x * laplacianStep G D f x :=
    sum_sq_laplacianStep_le hΔ hconn hD hreg hS1 hsupp
  have hc_nonneg : 0 ≤ ∑ x ∈ S, (laplacianStep G D f x) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcomm : ∀ x, laplacianStep G D (lazyStep G D f) x =
      lazyStep G D (laplacianStep G D f) x := by
    intro x
    simp only [laplacianStep, lazyStep, Finset.sum_sub_distrib]
    ring
  have hb_id : (∑ x ∈ S, f x * laplacianStep G D f x) -
      (∑ x ∈ S, lazyStep G D f x * laplacianStep G D (lazyStep G D f) x) =
      2 * (∑ x ∈ S, (laplacianStep G D f x) ^ 2) -
        ∑ x ∈ S, laplacianStep G D f x * laplacianStep G D (laplacianStep G D f) x := by
    have hstep1 : ∑ x ∈ S, lazyStep G D f x * laplacianStep G D (lazyStep G D f) x =
        ∑ x ∈ S, (lazyStep G D (lazyStep G D f) x) * laplacianStep G D f x := by
      simp_rw [hcomm]
      exact inner_lazyStep_symm hΔ hconn hS hsupp_P hsupp_L
    have hstep2 : ∑ x ∈ S, (f x - lazyStep G D (lazyStep G D f) x) * laplacianStep G D f x =
        ∑ x ∈ S, (2 * laplacianStep G D f x -
          laplacianStep G D (laplacianStep G D f) x) * laplacianStep G D f x := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have h1 : laplacianStep G D (laplacianStep G D f) x =
          laplacianStep G D f x - lazyStep G D (laplacianStep G D f) x := rfl
      have h2 : lazyStep G D (laplacianStep G D f) x =
          lazyStep G D f x - lazyStep G D (lazyStep G D f) x := (hcomm x).symm
      rw [h1, h2, laplacianStep_apply]; ring
    calc (∑ x ∈ S, f x * laplacianStep G D f x) -
          (∑ x ∈ S, lazyStep G D f x * laplacianStep G D (lazyStep G D f) x)
        = ∑ x ∈ S, (f x - lazyStep G D (lazyStep G D f) x) * laplacianStep G D f x := by
          rw [hstep1, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ x ∈ S, (2 * laplacianStep G D f x -
            laplacianStep G D (laplacianStep G D f) x) * laplacianStep G D f x := hstep2
      _ = 2 * (∑ x ∈ S, (laplacianStep G D f x) ^ 2) -
            ∑ x ∈ S, laplacianStep G D f x * laplacianStep G D (laplacianStep G D f) x := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hg_le : ∑ x ∈ S, laplacianStep G D f x * laplacianStep G D (laplacianStep G D f) x ≤
      ∑ x ∈ S, (laplacianStep G D f x) ^ 2 := by
    have hE1 := dirichletEnergy_eq_four_D_inner hΔ hconn hD hreg hS hsupp_L
    have hE2 := dirichletEnergy_le_four_D_sum_sq hΔ hconn hreg hS hsupp_L
    rw [hE1] at hE2
    exact le_of_mul_le_mul_left hE2 (by positivity)
  refine ⟨by linarith, by linarith, by linarith⟩

theorem card_ballFinset_ge_succ_of_infinite [Infinite V] {Δ : ℕ}
    (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected) (u : V) :
    ∀ R : ℕ, R + 1 ≤ (ballFinset hΔ R u).card := by
  intro R
  induction R with
  | zero =>
    have hu : u ∈ ballFinset hΔ 0 u := by rw [mem_ballFinset, mem_vertexMetricBall]; simp
    exact Finset.card_pos.mpr ⟨u, hu⟩
  | succ R ih =>
    have hsub : ballFinset hΔ R u ⊆ ballFinset hΔ (R + 1) u :=
      ballFinset_mono hΔ (Nat.le_succ R) u
    have hne : ballFinset hΔ R u ≠ ballFinset hΔ (R + 1) u := by
      intro heq
      obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset (ballFinset hΔ R u)
      obtain ⟨p⟩ := hconn u v
      have hwalk : ∀ {a b : V} (q : G.Walk a b),
          a ∈ ballFinset hΔ R u → b ∈ ballFinset hΔ R u := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons x y z hxy _ ihq =>
          intro hx
          exact ihq (heq ▸ neighbor_mem_ballFinset_succ hΔ hconn hx hxy)
      have hu0 : u ∈ ballFinset hΔ R u := by rw [mem_ballFinset, mem_vertexMetricBall]; simp
      exact hv (hwalk p hu0)
    have hlt : (ballFinset hΔ R u).card < (ballFinset hΔ (R + 1) u).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    omega

private lemma exists_lt_l2_lazyStep_iter [G.LocallyFinite] [Infinite V] {Δ D M : ℕ}
    (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected) (hD : 1 ≤ D)
    (hreg : ∀ x : V, G.degree x = D) (x₀ : V) {f : V → ℝ}
    (hsupp : ∀ x, x ∉ ballFinset hΔ M x₀ → f x = 0) (hnonneg : ∀ x, 0 ≤ f x)
    (hsum_pos : 0 < ∑ x ∈ ballFinset hΔ M x₀, f x) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∑ x ∈ ballFinset hΔ (M + N) x₀, ((lazyStep G D)^[N] f x) ^ 2 < ε := by
  classical
  by_contra hge
  push Not at hge
  let Mass : ℝ := ∑ x ∈ ballFinset hΔ M x₀, f x
  have hMass_pos : 0 < Mass := hsum_pos
  obtain ⟨K_raw, hK_raw⟩ := exists_nat_gt (2 * Mass ^ 2 / ε)
  let K : ℕ := max K_raw 1
  have hK_pos : 1 ≤ K := le_max_right _ _
  have hK_gt : 2 * Mass ^ 2 / ε < (K : ℝ) :=
    lt_of_lt_of_le hK_raw (by exact_mod_cast le_max_left K_raw 1)
  have hE_lb : ∀ t : ℕ,
      (ε / (2 * Mass)) ^ 2 / (K : ℝ) ≤
        dirichletEnergy G (ballFinset hΔ (M + t + 1) x₀) ((lazyStep G D)^[t] f) := by
    intro t
    let h : V → ℝ := (lazyStep G D)^[t] f
    have hh_supp : ∀ x, x ∉ ballFinset hΔ (M + t) x₀ → h x = 0 :=
      lazyStep_iter_support hΔ hconn D M x₀ hsupp t
    have hh_nonneg : ∀ x, 0 ≤ h x := lazyStep_iter_nonneg D hnonneg t
    have hh_sum : ∑ x ∈ ballFinset hΔ (M + t) x₀, h x = Mass :=
      sum_lazyStep_iter hΔ hconn hD hreg hsupp t
    have hh_l2 : ε ≤ ∑ x ∈ ballFinset hΔ (M + t) x₀, h x ^ 2 := hge t
    have hex_u : ∃ u ∈ ballFinset hΔ (M + t) x₀, ε / Mass ≤ h u := by
      by_contra hall
      push Not at hall
      have hlt : ∑ x ∈ ballFinset hΔ (M + t) x₀, h x ^ 2 <
          (ε / Mass) * ∑ x ∈ ballFinset hΔ (M + t) x₀, h x := by
        rw [Finset.mul_sum]
        have hne : (ballFinset hΔ (M + t) x₀).Nonempty := by
          refine ⟨x₀, ?_⟩; rw [mem_ballFinset, mem_vertexMetricBall]; simp
        have hlt_pt : ∀ x ∈ ballFinset hΔ (M + t) x₀, h x ^ 2 ≤ (ε / Mass) * h x := by
          intro x hx
          have h1 := (hall x hx).le
          rw [sq]
          exact mul_le_mul_of_nonneg_right h1 (hh_nonneg x)
        obtain ⟨u0, hu0, hpos0⟩ : ∃ u0 ∈ ballFinset hΔ (M + t) x₀, 0 < h u0 := by
          by_contra hno
          push Not at hno
          have h0 : ∑ x ∈ ballFinset hΔ (M + t) x₀, h x = 0 :=
            Finset.sum_eq_zero fun x hx ↦ le_antisymm (hno x hx) (hh_nonneg x)
          linarith
        exact Finset.sum_lt_sum hlt_pt ⟨u0, hu0, by
          rw [sq]; exact mul_lt_mul_of_pos_right (hall u0 hu0) hpos0⟩
      rw [hh_sum, div_mul_cancel₀ _ hMass_pos.ne'] at hlt
      linarith
    obtain ⟨u, huB, hhu⟩ := hex_u
    have hex_w : ∃ w ∈ ballFinset hΔ K u, h w < ε / (2 * Mass) := by
      by_contra hall
      push Not at hall
      have hcardK : (K + 1 : ℝ) ≤ ((ballFinset hΔ K u).card : ℝ) := by
        exact_mod_cast card_ballFinset_ge_succ_of_infinite hΔ hconn u K
      have hsum_big : ∑ x ∈ ballFinset hΔ K u, h x ≤ Mass := by
        let U := ballFinset hΔ K u ∪ ballFinset hΔ (M + t) x₀
        calc ∑ x ∈ ballFinset hΔ K u, h x
            ≤ ∑ x ∈ U, h x :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
                fun _ _ _ ↦ hh_nonneg _
          _ = ∑ x ∈ ballFinset hΔ (M + t) x₀, h x := by
              refine (Finset.sum_subset Finset.subset_union_right fun x _ hx ↦ hh_supp x hx).symm
          _ = Mass := hh_sum
      have hsum_lb : ((ballFinset hΔ K u).card : ℝ) * (ε / (2 * Mass)) ≤
          ∑ x ∈ ballFinset hΔ K u, h x := by
        calc ((ballFinset hΔ K u).card : ℝ) * (ε / (2 * Mass))
            = ∑ _ ∈ ballFinset hΔ K u, (ε / (2 * Mass)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ ballFinset hΔ K u, h x := Finset.sum_le_sum hall
      have hprod_gt : Mass < (K : ℝ) * (ε / (2 * Mass)) := by
        have h1 := mul_lt_mul_of_pos_right hK_gt (by positivity : 0 < ε / (2 * Mass))
        have heq : 2 * Mass ^ 2 / ε * (ε / (2 * Mass)) = Mass := by
          field_simp [hε.ne', hMass_pos.ne']
        linarith
      have hstep : (K : ℝ) * (ε / (2 * Mass)) ≤ ((ballFinset hΔ K u).card : ℝ) *
          (ε / (2 * Mass)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    obtain ⟨w, hwB, hhw⟩ := hex_w
    have hdw_le : G.dist u w ≤ K := by
      rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
        ← (hconn u w).coe_dist_eq_edist] at hwB
      exact_mod_cast hwB
    obtain ⟨p, hp⟩ := exists_isGeodesicList hconn u w
    have hlen : p.length = G.dist u w + 1 := hp.1
    let m : ℕ := G.dist u w
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      have huw : u = w := (hconn.dist_eq_zero_iff).mp hm0
      subst huw
      have : ε / (2 * Mass) < ε / Mass := by
        rw [div_lt_div_iff₀ (by positivity) hMass_pos]; nlinarith
      linarith
    have htele : h w - h u =
        ∑ i : Fin m, (h (p[i.1 + 1]'(by rw [hlen]; omega)) - h (p[i.1]'(by rw [hlen]; omega))) := by
      have hsub : ∀ k (hk : k < p.length),
          h (p[k]'hk) - h (p[0]'(by omega)) =
            ∑ i : Fin k, (h (p[i.1 + 1]'(by omega)) - h (p[i.1]'(by omega))) := by
        intro k
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [← ih (by omega)]
          ring
      have hp0 : p[0]'(by omega) = u := by
        have hhead := hp.2.1
        cases p with
        | nil => simp at hhead
        | cons a l => simpa using hhead
      have hpm : p[m]'(by rw [hlen]; omega) = w := by
        have hlast := hp.2.2.1
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
        have hidx : p.length - 1 = m := by omega
        simpa [hidx] using Option.some.inj hlast
      have hsubm := hsub m (by rw [hlen]; omega)
      rwa [hp0, hpm] at hsubm
    have hdiff_gt : ε / (2 * Mass) < h u - h w := by
      have : h u - h w > ε / Mass - ε / (2 * Mass) := by linarith
      have heq : ε / Mass - ε / (2 * Mass) = ε / (2 * Mass) := by
        field_simp [hMass_pos.ne']; ring
      linarith
    have hcs : (h u - h w) ^ 2 ≤ (m : ℝ) *
        ∑ i : Fin m,
          (h (p[i.1 + 1]'(by rw [hlen]; omega)) - h (p[i.1]'(by rw [hlen]; omega))) ^ 2 := by
      have h1 : (h u - h w) ^ 2 = (h w - h u) ^ 2 := by ring
      rw [h1, htele]
      simpa [Finset.card_univ, Fintype.card_fin] using
        sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
          (f := fun i : Fin m ↦
            h (p[i.1 + 1]'(by rw [hlen]; omega)) - h (p[i.1]'(by rw [hlen]; omega)))
    have hpath_le_E : ∑ i : Fin m,
        (h (p[i.1 + 1]'(by rw [hlen]; omega)) - h (p[i.1]'(by rw [hlen]; omega))) ^ 2 ≤
        dirichletEnergy G (ballFinset hΔ (M + t + 1) x₀) h := by
      let S1 := ballFinset hΔ (M + t + 1) x₀
      have hnodup : p.Nodup := isGeodesicList_nodup hconn hp
      have hinj : Function.Injective (fun i : Fin m ↦ p[i.1]'(by rw [hlen]; omega)) := by
        intro i j hij
        have hnd := List.nodup_iff_injective_getElem.mp hnodup
        exact Fin.ext (Fin.mk.inj (hnd (a₁ := ⟨i.1, by rw [hlen]; omega⟩)
          (a₂ := ⟨j.1, by rw [hlen]; omega⟩) hij))
      let I_in := Finset.univ.filter fun i : Fin m ↦ (p[i.1]'(by rw [hlen]; omega)) ∈ S1
      have hout_zero : ∀ i : Fin m, i ∉ I_in →
          (h (p[i.1 + 1]'(by rw [hlen]; omega)) - h (p[i.1]'(by rw [hlen]; omega))) ^ 2 = 0 := by
        intro i hi
        have hnotS1 : (p[i.1]'(by rw [hlen]; omega)) ∉ S1 := by
          simpa [I_in] using hi
        have hnot0 : (p[i.1]'(by rw [hlen]; omega)) ∉ ballFinset hΔ (M + t) x₀ :=
          fun hmem ↦ hnotS1 (ballFinset_mono hΔ (Nat.le_succ _) x₀ hmem)
        have hadj : G.Adj (p[i.1]'(by rw [hlen]; omega)) (p[i.1 + 1]'(by rw [hlen]; omega)) :=
          hp.2.2.2 i.1 (by omega)
        have hnot1 : (p[i.1 + 1]'(by rw [hlen]; omega)) ∉ ballFinset hΔ (M + t) x₀ :=
          fun hmem ↦ hnotS1 (neighbor_mem_ballFinset_succ hΔ hconn hmem hadj.symm)
        rw [hh_supp _ hnot0, hh_supp _ hnot1]; ring
      calc ∑ i : Fin m,
            (h (p[i.1 + 1]'(by rw [hlen]; omega)) - h (p[i.1]'(by rw [hlen]; omega))) ^ 2
          = ∑ i ∈ I_in,
              (h (p[i.1 + 1]'(by rw [hlen]; omega)) - h (p[i.1]'(by rw [hlen]; omega))) ^ 2 := by
            refine (Finset.sum_subset (Finset.subset_univ I_in) fun i _ hi ↦ hout_zero i hi).symm
        _ ≤ ∑ i ∈ I_in, ∑ v ∈ G.neighborFinset (p[i.1]'(by rw [hlen]; omega)),
              (h (p[i.1]'(by rw [hlen]; omega)) - h v) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hadj : G.Adj (p[i.1]'(by rw [hlen]; omega)) (p[i.1 + 1]'(by rw [hlen]; omega)) :=
              hp.2.2.2 i.1 (by omega)
            have hsq : (h (p[i.1 + 1]'(by rw [hlen]; omega)) -
                h (p[i.1]'(by rw [hlen]; omega))) ^ 2 =
                (h (p[i.1]'(by rw [hlen]; omega)) - h (p[i.1 + 1]'(by rw [hlen]; omega))) ^ 2 := by
              ring
            rw [hsq]
            exact Finset.single_le_sum (f := fun v ↦ (h (p[i.1]'(by rw [hlen]; omega)) - h v) ^ 2)
              (fun _ _ ↦ sq_nonneg _) ((mem_neighborFinset G _ _).mpr hadj)
        _ = ∑ x ∈ I_in.image (fun i : Fin m ↦ p[i.1]'(by rw [hlen]; omega)),
              ∑ v ∈ G.neighborFinset x, (h x - h v) ^ 2 :=
            (Finset.sum_image (f := fun x ↦ ∑ v ∈ G.neighborFinset x, (h x - h v) ^ 2)
              (fun i₁ _ i₂ _ heq ↦ hinj heq)).symm
        _ ≤ dirichletEnergy G S1 h :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun x hx ↦ by
                rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
                exact (Finset.mem_filter.mp hi).2)
              (fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hm_le_K : (m : ℝ) ≤ (K : ℝ) := by exact_mod_cast hdw_le
    have hKposR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsq_lt : (ε / (2 * Mass)) ^ 2 ≤ (h u - h w) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiff_gt.le 2
    have hE_nonneg : 0 ≤ dirichletEnergy G (ballFinset hΔ (M + t + 1) x₀) h :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [div_le_iff₀ hKposR]
    calc (ε / (2 * Mass)) ^ 2 ≤ (m : ℝ) *
            ∑ i : Fin m,
              (h (p[i.1 + 1]'(by rw [hlen]; omega)) - h (p[i.1]'(by rw [hlen]; omega))) ^ 2 :=
          hsq_lt.trans hcs
      _ ≤ (m : ℝ) * dirichletEnergy G (ballFinset hΔ (M + t + 1) x₀) h :=
          mul_le_mul_of_nonneg_left hpath_le_E (Nat.cast_nonneg m)
      _ ≤ (K : ℝ) * dirichletEnergy G (ballFinset hΔ (M + t + 1) x₀) h :=
          mul_le_mul_of_nonneg_right hm_le_K hE_nonneg
      _ = dirichletEnergy G (ballFinset hΔ (M + t + 1) x₀) h * (K : ℝ) := mul_comm _ _
  -- Now telescope a_0 - a_T ≥ T * c_min for large T, contradiction!
  let c_min : ℝ := (ε / (2 * Mass)) ^ 2 / (4 * (D : ℝ) * (K : ℝ))
  have hc_min_pos : 0 < c_min := by
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  let a0 : ℝ := ∑ x ∈ ballFinset hΔ M x₀, f x ^ 2
  obtain ⟨T, hT⟩ := exists_nat_gt (a0 / c_min)
  have hstep : ∀ t : ℕ,
      c_min ≤ (∑ x ∈ ballFinset hΔ (M + t) x₀, ((lazyStep G D)^[t] f x) ^ 2) -
        (∑ x ∈ ballFinset hΔ (M + (t + 1)) x₀, ((lazyStep G D)^[t + 1] f x) ^ 2) := by
    intro t
    let S2 := ballFinset hΔ (M + t + 2) x₀
    have hsupp_t := lazyStep_iter_support hΔ hconn D M x₀ hsupp t
    have hsupp_t1 := lazyStep_iter_support hΔ hconn D M x₀ hsupp (t + 1)
    have hbnd := l2_and_energy_step_bounds hΔ hconn hD hreg (M := M + t) (x₀ := x₀) (S := S2)
      subset_rfl hsupp_t
    have ha0_eq : ∑ x ∈ S2, ((lazyStep G D)^[t] f x) ^ 2 =
        ∑ x ∈ ballFinset hΔ (M + t) x₀, ((lazyStep G D)^[t] f x) ^ 2 := by
      refine (Finset.sum_subset (ballFinset_mono hΔ (by omega) x₀) fun x _ hx ↦ ?_).symm
      simp [hsupp_t x hx]
    have ha1_eq : ∑ x ∈ S2, (lazyStep G D ((lazyStep G D)^[t] f) x) ^ 2 =
        ∑ x ∈ ballFinset hΔ (M + (t + 1)) x₀, ((lazyStep G D)^[t + 1] f x) ^ 2 := by
      simp_rw [← Function.iterate_succ_apply' (lazyStep G D) t f]
      refine (Finset.sum_subset (ballFinset_mono hΔ (by omega) x₀) fun x _ hx ↦ ?_).symm
      simp [hsupp_t1 x hx]
    have hS1_sub : ballFinset hΔ (M + t + 1) x₀ ⊆ S2 := ballFinset_mono hΔ (by omega) x₀
    have hE_eq := dirichletEnergy_eq_four_D_inner hΔ hconn hD hreg (M := M + t) (x₀ := x₀)
      (S := S2) hS1_sub hsupp_t
    have hE_mono : dirichletEnergy G (ballFinset hΔ (M + t + 1) x₀) ((lazyStep G D)^[t] f) ≤
        dirichletEnergy G S2 ((lazyStep G D)^[t] f) :=
      Finset.sum_le_sum_of_subset_of_nonneg hS1_sub
        fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    have hc_le_b0 : c_min ≤
        ∑ x ∈ S2, (lazyStep G D)^[t] f x * laplacianStep G D ((lazyStep G D)^[t] f) x := by
      have h1 := (hE_lb t).trans hE_mono
      rw [hE_eq] at h1
      have h2 : (ε / (2 * Mass)) ^ 2 / (K : ℝ) / (4 * (D : ℝ)) ≤
          ∑ x ∈ S2, (lazyStep G D)^[t] f x * laplacianStep G D ((lazyStep G D)^[t] f) x := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (D : ℝ))]; linarith
      have heq : c_min = (ε / (2 * Mass)) ^ 2 / (K : ℝ) / (4 * (D : ℝ)) := by
        dsimp only [c_min]; rw [div_div]; ring
      rwa [heq]
    have hdiff := hbnd.1
    rw [ha0_eq, ha1_eq] at hdiff
    exact hc_le_b0.trans hdiff
  have htele_sum : (T : ℝ) * c_min ≤
      a0 - ∑ x ∈ ballFinset hΔ (M + T) x₀, ((lazyStep G D)^[T] f x) ^ 2 := by
    let g_seq : ℕ → ℝ := fun t ↦
      ∑ x ∈ ballFinset hΔ (M + t) x₀, ((lazyStep G D)^[t] f x) ^ 2
    have hsum : ∀ n, ∑ t ∈ Finset.range n, (g_seq t - g_seq (t + 1)) = g_seq 0 - g_seq n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]; ring
    calc (T : ℝ) * c_min = ∑ _ ∈ Finset.range T, c_min := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range T, (g_seq t - g_seq (t + 1)) :=
          Finset.sum_le_sum fun t _ ↦ hstep t
      _ = g_seq 0 - g_seq T := hsum T
      _ = a0 - ∑ x ∈ ballFinset hΔ (M + T) x₀, ((lazyStep G D)^[T] f x) ^ 2 := by
          simp [g_seq, a0]
  have haT_nonneg : 0 ≤ ∑ x ∈ ballFinset hΔ (M + T) x₀, ((lazyStep G D)^[T] f x) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hT_gt : a0 < (T : ℝ) * c_min := (div_lt_iff₀ hc_min_pos).mp hT
  linarith

private lemma exists_folner_ball [DecidableEq V] [G.LocallyFinite] {Δ D : ℕ}
    (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected) (hD : 1 ≤ D)
    (hreg : ∀ x : V, G.degree x = D) (x₀ : V) (hweak : G.HasWeaklyPolynomialVolumeGrowth)
    {η : ℝ} (hη : 0 < η) :
    ∃ R : ℕ,
      dirichletEnergy G (ballFinset hΔ (R + 1) x₀)
        (fun x ↦ if x ∈ ballFinset hΔ R x₀ then (1 : ℝ) else 0) <
        η * ((ballFinset hΔ R x₀).card : ℝ) := by
  classical
  obtain ⟨C, hC, d, u, hu, _, hbound⟩ := hweak
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  let θ : ℝ := η / (2 * (D : ℝ))
  have hθ_pos : 0 < θ := by positivity
  have hex_ratio : ∃ R : ℕ,
      ((ballFinset hΔ (R + 1) x₀).card : ℝ) < (1 + θ) * ((ballFinset hΔ R x₀).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hpow : ∀ R : ℕ, (1 + θ) ^ R ≤ ((ballFinset hΔ R x₀).card : ℝ) := by
      intro R
      induction R with
      | zero =>
        have hx0 : x₀ ∈ ballFinset hΔ 0 x₀ := by rw [mem_ballFinset, mem_vertexMetricBall]; simp
        have h1 : 1 ≤ (ballFinset hΔ 0 x₀).card := Finset.card_pos.mpr ⟨x₀, hx0⟩
        simpa using (Nat.one_le_cast (α := ℝ)).mpr h1
      | succ R ih =>
        calc (1 + θ) ^ (R + 1) = (1 + θ) * (1 + θ) ^ R := by rw [pow_succ, mul_comm]
          _ ≤ (1 + θ) * ((ballFinset hΔ R x₀).card : ℝ) :=
              mul_le_mul_of_nonneg_left ih (by linarith)
          _ ≤ ((ballFinset hΔ (R + 1) x₀).card : ℝ) := hall R
    have htend := tendsto_pow_const_div_const_pow_of_one_lt d (by linarith : (1 : ℝ) < 1 + θ)
    have hev := (tendsto_order.mp htend).2 (1 / (2 * C)) (by positivity)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N0, hN0⟩ := hev
    have huN : ∀ n, n ≤ u n := by
      intro n
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hu (Nat.lt_succ_self n)))
    have hlt := hN0 (u N0) (huN N0)
    have h1θ_pos : 0 < (1 + θ) ^ (u N0) := pow_pos (by linarith) _
    have hlt2 : C * (u N0 : ℝ) ^ d < (1 + θ) ^ (u N0) := by
      rw [div_lt_iff₀ h1θ_pos] at hlt
      have h3 := mul_lt_mul_of_pos_left hlt hC
      have heq : C * (1 / (2 * C) * (1 + θ) ^ (u N0)) = (1 / 2) * (1 + θ) ^ (u N0) := by
        field_simp [hC.ne']
      linarith
    have hbd : ((ballFinset hΔ (u N0) x₀).card : ℝ) ≤ C * (u N0 : ℝ) ^ d := by
      rw [card_ballFinset]; exact (hbound x₀ N0).2
    linarith [hpow (u N0)]
  obtain ⟨R, hR⟩ := hex_ratio
  refine ⟨R, ?_⟩
  let B0 := ballFinset hΔ R x₀
  let B1 := ballFinset hΔ (R + 1) x₀
  let f : V → ℝ := fun x ↦ if x ∈ B0 then (1 : ℝ) else 0
  have hE_le : dirichletEnergy G B1 f ≤ 2 * (D : ℝ) * ((B1.card : ℝ) - (B0.card : ℝ)) := by
    have hterm_le : ∀ x ∈ B1, ∑ y ∈ G.neighborFinset x, (f x - f y) ^ 2 ≤
        ∑ y ∈ G.neighborFinset x,
          ((if x ∈ B1 \ B0 then (1 : ℝ) else 0) + (if y ∈ B1 \ B0 then (1 : ℝ) else 0)) := by
      intro x hx
      refine Finset.sum_le_sum fun y hy ↦ ?_
      have hadj : G.Adj x y := (mem_neighborFinset G x y).mp hy
      by_cases hx0 : x ∈ B0 <;> by_cases hy0 : y ∈ B0
      · dsimp only [f]
        simp only [hx0, hy0, ↓reduceIte, sub_self, sq, mul_zero]
        exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
      · have hy1 : y ∈ B1 := neighbor_mem_ballFinset_succ hΔ hconn hx0 hadj
        have hyS : y ∈ B1 \ B0 := Finset.mem_sdiff.mpr ⟨hy1, hy0⟩
        have hxNS : x ∉ B1 \ B0 := fun h ↦ (Finset.mem_sdiff.mp h).2 hx0
        dsimp only [f]
        simp only [hx0, hy0, hyS, hxNS, ↓reduceIte]
        norm_num
      · have hxS : x ∈ B1 \ B0 := Finset.mem_sdiff.mpr ⟨hx, hx0⟩
        have hyNS : y ∉ B1 \ B0 := fun h ↦ (Finset.mem_sdiff.mp h).2 hy0
        dsimp only [f]
        simp only [hx0, hy0, hxS, hyNS, ↓reduceIte]
        norm_num
      · dsimp only [f]
        simp only [hx0, hy0, ↓reduceIte, sub_self, sq, mul_zero]
        exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    have hswap : ∑ x ∈ B1, ∑ y ∈ G.neighborFinset x, (if y ∈ B1 \ B0 then (1 : ℝ) else 0) ≤
        ∑ x ∈ B1, ∑ _ ∈ G.neighborFinset x, (if x ∈ B1 \ B0 then (1 : ℝ) else 0) := by
      have h1 : ∀ x ∈ B1, ∑ y ∈ G.neighborFinset x, (if y ∈ B1 \ B0 then (1 : ℝ) else 0) =
          ∑ y ∈ B1, if G.Adj x y ∧ y ∈ B1 \ B0 then (1 : ℝ) else 0 := by
        intro x _
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext y
        simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_sdiff]
        tauto
      have h2 : ∑ x ∈ B1, ∑ y ∈ B1, (if G.Adj x y ∧ y ∈ B1 \ B0 then (1 : ℝ) else 0) =
          ∑ y ∈ B1, ∑ x ∈ B1, (if G.Adj y x ∧ y ∈ B1 \ B0 then (1 : ℝ) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases h : G.Adj x y
        · simp [h, h.symm]
        · have h' : ¬ G.Adj y x := fun h0 ↦ h h0.symm
          simp [h, h']
      rw [Finset.sum_congr rfl h1, h2]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hy : y ∈ B1 \ B0
      · simp only [hy, and_true, ↓reduceIte]
        rw [← Finset.sum_filter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
          mul_one, mul_one]
        refine Nat.cast_le.mpr (Finset.card_le_card fun x hx ↦ ?_)
        exact (mem_neighborFinset G y x).mpr (Finset.mem_filter.mp hx).2
      · simp [hy]
    have hdeg_sdiff : ∑ x ∈ B1, ∑ _ ∈ G.neighborFinset x, (if x ∈ B1 \ B0 then (1 : ℝ) else 0) =
        (D : ℝ) * ((B1.card : ℝ) - (B0.card : ℝ)) := by
      have hsub : B0 ⊆ B1 := ballFinset_mono hΔ (Nat.le_succ R) x₀
      have hcard_sd : ((B1 \ B0).card : ℝ) = (B1.card : ℝ) - (B0.card : ℝ) := by
        rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
      have hfilt : B1.filter (· ∈ B1 \ B0) = B1 \ B0 := by
        ext x; simp [Finset.mem_sdiff]
      calc ∑ x ∈ B1, ∑ _ ∈ G.neighborFinset x, (if x ∈ B1 \ B0 then (1 : ℝ) else 0)
          = ∑ x ∈ B1, (D : ℝ) * (if x ∈ B1 \ B0 then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree, hreg x]
        _ = (D : ℝ) * ∑ x ∈ B1, (if x ∈ B1 \ B0 then (1 : ℝ) else 0) :=
            (Finset.mul_sum _ _ _).symm
        _ = (D : ℝ) * ((B1 \ B0).card : ℝ) := by
            rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = (D : ℝ) * ((B1.card : ℝ) - (B0.card : ℝ)) := by rw [hcard_sd]
    calc dirichletEnergy G B1 f
        ≤ ∑ x ∈ B1, ∑ y ∈ G.neighborFinset x,
            ((if x ∈ B1 \ B0 then (1 : ℝ) else 0) + (if y ∈ B1 \ B0 then (1 : ℝ) else 0)) :=
          Finset.sum_le_sum hterm_le
      _ = (∑ x ∈ B1, ∑ _ ∈ G.neighborFinset x, (if x ∈ B1 \ B0 then (1 : ℝ) else 0)) +
            (∑ x ∈ B1, ∑ y ∈ G.neighborFinset x, (if y ∈ B1 \ B0 then (1 : ℝ) else 0)) := by
          simp_rw [Finset.sum_add_distrib]
      _ ≤ 2 * (∑ x ∈ B1, ∑ _ ∈ G.neighborFinset x, (if x ∈ B1 \ B0 then (1 : ℝ) else 0)) := by
          linarith
      _ = 2 * (D : ℝ) * ((B1.card : ℝ) - (B0.card : ℝ)) := by rw [hdeg_sdiff]; ring
  have hstrict : 2 * (D : ℝ) * ((B1.card : ℝ) - (B0.card : ℝ)) < η * (B0.card : ℝ) := by
    have h1 : (B1.card : ℝ) - (B0.card : ℝ) < θ * (B0.card : ℝ) := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < 2 * (D : ℝ))
    have heq : 2 * (D : ℝ) * (θ * (B0.card : ℝ)) = η * (B0.card : ℝ) := by
      dsimp only [θ]; field_simp [hDpos.ne']
    linarith
  exact hE_le.trans_lt hstrict

/-- **Existence of finitely supported almost-harmonic unit-energy functions**:
on any infinite connected locally finite vertex-transitive graph `G` of weakly polynomial volume
growth, for every `δ > 0` there exist `M : ℕ` and `g : V → ℝ` supported on `ballFinset hΔ M x₀`
such that `dirichletEnergy G (ballFinset hΔ (M + 1) x₀) g = 1` and
`∑ x ∈ ballFinset hΔ (M + 1) x₀, (laplacianStep G D g x) ^ 2 < δ`. -/
theorem exists_almost_harmonic_unit_energy [G.LocallyFinite] [Infinite V] {Δ D : ℕ}
    (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected) (hD : 1 ≤ D)
    (hreg : ∀ x : V, G.degree x = D) (x₀ : V) (hweak : G.HasWeaklyPolynomialVolumeGrowth)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (M : ℕ) (g : V → ℝ),
      (∀ x, x ∉ ballFinset hΔ M x₀ → g x = 0) ∧
      dirichletEnergy G (ballFinset hΔ (M + 1) x₀) g = 1 ∧
      ∑ x ∈ ballFinset hΔ (M + 1) x₀, (laplacianStep G D g x) ^ 2 < δ := by
  classical
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  let δ₀ : ℝ := min (1 / 2 : ℝ) δ
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) hδ
  have hδ₀_le_half : δ₀ ≤ 1 / 2 := min_le_left _ _
  have hδ₀_le : δ₀ ≤ δ := min_le_right _ _
  obtain ⟨R, hFolner⟩ := exists_folner_ball hΔ hconn hD hreg x₀ hweak
    (η := 2 * (D : ℝ) * δ₀) (by positivity)
  let f : V → ℝ := fun x ↦ if x ∈ ballFinset hΔ R x₀ then (1 : ℝ) else 0
  have hf_supp : ∀ x, x ∉ ballFinset hΔ R x₀ → f x = 0 := fun x hx ↦ by
    dsimp only [f]; simp only [hx, ↓reduceIte]
  have hf_nonneg : ∀ x, 0 ≤ f x := fun x ↦ by dsimp only [f]; split_ifs <;> norm_num
  have ha0_eq : ∑ x ∈ ballFinset hΔ R x₀, f x ^ 2 = ((ballFinset hΔ R x₀).card : ℝ) := by
    have h1 : ∀ x ∈ ballFinset hΔ R x₀, f x ^ 2 = 1 := fun x hx ↦ by
      dsimp only [f]; simp only [hx, ↓reduceIte, one_pow]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum_f : ∑ x ∈ ballFinset hΔ R x₀, f x = ((ballFinset hΔ R x₀).card : ℝ) := by
    have h1 : ∀ x ∈ ballFinset hΔ R x₀, f x = 1 := fun x hx ↦ by
      dsimp only [f]; simp only [hx, ↓reduceIte]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hx0_mem : x₀ ∈ ballFinset hΔ R x₀ := by rw [mem_ballFinset, mem_vertexMetricBall]; simp
  have hcard_pos : (0 : ℝ) < ((ballFinset hΔ R x₀).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨x₀, hx0_mem⟩)
  let a : ℕ → ℝ := fun t ↦
    ∑ x ∈ ballFinset hΔ (R + t) x₀, ((lazyStep G D)^[t] f x) ^ 2
  let b : ℕ → ℝ := fun t ↦
    ∑ x ∈ ballFinset hΔ (R + t + 1) x₀,
      (lazyStep G D)^[t] f x * laplacianStep G D ((lazyStep G D)^[t] f) x
  let c : ℕ → ℝ := fun t ↦
    ∑ x ∈ ballFinset hΔ (R + t + 1) x₀, (laplacianStep G D ((lazyStep G D)^[t] f) x) ^ 2
  have hb_eq_E : ∀ t, dirichletEnergy G (ballFinset hΔ (R + t + 1) x₀) ((lazyStep G D)^[t] f) =
      4 * (D : ℝ) * b t := fun t ↦
    dirichletEnergy_eq_four_D_inner hΔ hconn hD hreg subset_rfl
      (lazyStep_iter_support hΔ hconn D R x₀ hf_supp t)
  have hb_nonneg : ∀ t, 0 ≤ b t := by
    intro t
    have hE : 0 ≤ dirichletEnergy G (ballFinset hΔ (R + t + 1) x₀) ((lazyStep G D)^[t] f) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [hb_eq_E t] at hE
    nlinarith
  have hc_nonneg : ∀ t, 0 ≤ c t := fun t ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hstep_all : ∀ t, a t - a (t + 1) ≤ 2 * b t ∧ c t ≤ b t - b (t + 1) := by
    intro t
    let S2 := ballFinset hΔ (R + t + 2) x₀
    have hsupp_t := lazyStep_iter_support hΔ hconn D R x₀ hf_supp t
    have hsupp_t1 := lazyStep_iter_support hΔ hconn D R x₀ hf_supp (t + 1)
    have hsupp_Lt := laplacianStep_support hΔ hconn D (R + t) x₀ hsupp_t
    have hbnd := l2_and_energy_step_bounds hΔ hconn hD hreg (M := R + t) (x₀ := x₀) (S := S2)
      subset_rfl hsupp_t
    have ha_t : ∑ x ∈ S2, ((lazyStep G D)^[t] f x) ^ 2 = a t := by
      refine (Finset.sum_subset (ballFinset_mono hΔ (by omega) x₀) fun x _ hx ↦ ?_).symm
      rw [hsupp_t x hx]; ring
    have ha_t1 : ∑ x ∈ S2, (lazyStep G D ((lazyStep G D)^[t] f) x) ^ 2 = a (t + 1) := by
      simp_rw [← Function.iterate_succ_apply' (lazyStep G D) t f]
      refine (Finset.sum_subset (ballFinset_mono hΔ (by omega) x₀) fun x _ hx ↦ ?_).symm
      rw [hsupp_t1 x hx]; ring
    have hb_t : ∑ x ∈ S2, (lazyStep G D)^[t] f x * laplacianStep G D ((lazyStep G D)^[t] f) x =
        b t := by
      refine (Finset.sum_subset (ballFinset_mono hΔ (by omega) x₀) fun x _ hx ↦ ?_).symm
      rw [hsupp_Lt x hx, mul_zero]
    have hb_t1 : ∑ x ∈ S2, lazyStep G D ((lazyStep G D)^[t] f) x *
        laplacianStep G D (lazyStep G D ((lazyStep G D)^[t] f)) x = b (t + 1) := by
      have hS_eq : R + (t + 1) + 1 = R + t + 2 := by omega
      simp_rw [← Function.iterate_succ_apply' (lazyStep G D) t f]
      dsimp only [b, S2]
      rw [hS_eq]
    have hc_t : ∑ x ∈ S2, (laplacianStep G D ((lazyStep G D)^[t] f) x) ^ 2 = c t := by
      refine (Finset.sum_subset (ballFinset_mono hΔ (by omega) x₀) fun x _ hx ↦ ?_).symm
      rw [hsupp_Lt x hx]; ring
    rw [ha_t, ha_t1, hb_t, hb_t1, hc_t] at hbnd
    exact ⟨hbnd.2.1, hbnd.2.2⟩
  have hb0_lt : (2 / δ₀) * b 0 < a 0 := by
    have hE0 := hb_eq_E 0
    simp only [add_zero, Function.iterate_zero_apply] at hE0
    have h1 : 4 * (D : ℝ) * b 0 < 2 * (D : ℝ) * δ₀ * a 0 := by
      dsimp only [a]; simp only [add_zero, Function.iterate_zero_apply, ha0_eq]
      rw [← hE0]; exact hFolner
    have h2 : 2 * b 0 < δ₀ * a 0 := by nlinarith
    rw [div_mul_eq_mul_div, div_lt_iff₀ hδ₀_pos]
    linarith
  have hex_t : ∃ t : ℕ, 0 < b t ∧ c t < δ₀ * b t := by
    by_contra hno
    push Not at hno
    have hge_all : ∀ t, δ₀ * b t ≤ c t := by
      intro t
      rcases eq_or_lt_of_le (hb_nonneg t) with hb0 | hbpos
      · rw [← hb0, mul_zero]; exact hc_nonneg t
      · exact hno t hbpos
    have hdecay : ∀ t, b t ≤ (1 - δ₀) ^ t * b 0 := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        have hstep := (hstep_all t).2
        have h1 : b (t + 1) ≤ (1 - δ₀) * b t := by linarith [hge_all t]
        calc b (t + 1) ≤ (1 - δ₀) * b t := h1
          _ ≤ (1 - δ₀) * ((1 - δ₀) ^ t * b 0) :=
              mul_le_mul_of_nonneg_left ih (by linarith)
          _ = (1 - δ₀) ^ (t + 1) * b 0 := by rw [pow_succ]; ring
    have hε_pos : 0 < a 0 - (2 / δ₀) * b 0 := by linarith
    obtain ⟨N, hN⟩ := exists_lt_l2_lazyStep_iter hΔ hconn hD hreg x₀ hf_supp hf_nonneg
      (by rw [hsum_f]; exact hcard_pos) hε_pos
    have htele : a 0 - a N ≤ (2 / δ₀) * b 0 := by
      have hsum_eq : ∀ n, ∑ t ∈ Finset.range n, (a t - a (t + 1)) = a 0 - a n := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [Finset.sum_range_succ, ih]; ring
      have hgeom : ∑ t ∈ Finset.range N, (1 - δ₀) ^ t ≤ 1 / δ₀ := by
        have hgs := geom_sum_eq (x := 1 - δ₀) (by linarith : 1 - δ₀ ≠ 1) N
        rw [hgs]
        have hpow_nonneg : 0 ≤ (1 - δ₀) ^ N := pow_nonneg (by linarith) N
        have heq : ((1 - δ₀) ^ N - 1) / (1 - δ₀ - 1) = (1 - (1 - δ₀) ^ N) / δ₀ := by
          have hneg : 1 - δ₀ - 1 = -δ₀ := by ring
          rw [hneg, div_neg]; ring
        rw [heq]
        exact div_le_div_of_nonneg_right (by linarith) hδ₀_pos.le
      calc a 0 - a N = ∑ t ∈ Finset.range N, (a t - a (t + 1)) := (hsum_eq N).symm
        _ ≤ ∑ t ∈ Finset.range N, 2 * b t := Finset.sum_le_sum fun t _ ↦ (hstep_all t).1
        _ ≤ ∑ t ∈ Finset.range N, 2 * ((1 - δ₀) ^ t * b 0) :=
            Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hdecay t) (by norm_num)
        _ = 2 * b 0 * ∑ t ∈ Finset.range N, (1 - δ₀) ^ t := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ 2 * b 0 * (1 / δ₀) :=
            mul_le_mul_of_nonneg_left hgeom (by linarith [hb_nonneg 0])
        _ = (2 / δ₀) * b 0 := by ring
    have haN_lt : a N < a 0 - (2 / δ₀) * b 0 := hN
    linarith
  obtain ⟨t, hbt_pos, hct_lt⟩ := hex_t
  let h : V → ℝ := (lazyStep G D)^[t] f
  let E : ℝ := dirichletEnergy G (ballFinset hΔ (R + t + 1) x₀) h
  have hE_eq : E = 4 * (D : ℝ) * b t := hb_eq_E t
  have hE_pos : 0 < E := by rw [hE_eq]; positivity
  let s : ℝ := (Real.sqrt E)⁻¹
  let g : V → ℝ := fun x ↦ s * h x
  refine ⟨R + t, g, fun x hx ↦ ?_, ?_, ?_⟩
  · dsimp only [g, h]
    rw [lazyStep_iter_support hΔ hconn D R x₀ hf_supp t x hx, mul_zero]
  · have hE_scale : dirichletEnergy G (ballFinset hΔ (R + t + 1) x₀) g = s ^ 2 * E := by
      dsimp only [E]
      unfold dirichletEnergy
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      dsimp only [g]; ring
    rw [hE_scale]
    dsimp only [s]
    rw [inv_pow, Real.sq_sqrt hE_pos.le, inv_mul_cancel₀ hE_pos.ne']
  · have hL_scale : ∀ x, laplacianStep G D g x = s * laplacianStep G D h x := by
      intro x
      simp only [laplacianStep, lazyStep, g, ← Finset.mul_sum]
      ring
    have hc_scale : ∑ x ∈ ballFinset hΔ (R + t + 1) x₀, (laplacianStep G D g x) ^ 2 =
        s ^ 2 * c t := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hL_scale x, mul_pow]
    rw [hc_scale]
    have hs2 : s ^ 2 = E⁻¹ := by dsimp only [s]; rw [inv_pow, Real.sq_sqrt hE_pos.le]
    rw [hs2, inv_mul_eq_div, div_lt_iff₀ hE_pos, hE_eq]
    have h4D : (1 : ℝ) ≤ 4 * (D : ℝ) := by
      have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
      linarith
    have h1 : c t < δ * b t := hct_lt.trans_le (mul_le_mul_of_nonneg_right hδ₀_le hbt_pos.le)
    nlinarith [mul_pos hδ hbt_pos]

end LazyWalk

end SimpleGraph
