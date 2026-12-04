module

public import PaperLib.GroupTheory.AsymptoticRigidity.Trofimov.LazyWalk
public import Mathlib.Topology.Order.Compact

/-!
# Existence of Non-Constant Lipschitz Harmonic Functions

Construction (under standard Lean axioms) of a non-constant Lipschitz harmonic function on any
infinite connected
locally finite vertex-transitive graph `G` with weakly polynomial volume growth, via unimodular
kernel averaging and Tychonoff compactness (no countability or diagonal extraction required).

## Main declarations

* `SimpleGraph.exists_nonconst_lipschitzHarmonic_of_weaklyPolynomial`: on any infinite connected
  locally finite graph `G` with a vertex-transitive automorphism subgroup `H ≤ (G ≃g G)` and
  weakly polynomial volume growth, there exists a non-constant `f : LipschitzHarmonic G`.
-/

@[expose] public section

open Set Finset BigOperators Filter
open scoped Topology

namespace SimpleGraph

section HarmonicExistence

variable {V : Type*} {G : SimpleGraph V}

/-- Orbit-partition averaging identity on a finite `K`-invariant set `A`: summing the `K`-orbit
averages of `φ` over all `a ∈ A` recovers `∑ b ∈ A, φ b`. -/
private lemma sum_orbit_avg_eq_sum {K α : Type*} [Group K] [MulAction K α]
    (A : Finset α) (orb : α → Finset α)
    (horb_sub : ∀ a ∈ A, orb a ⊆ A)
    (horb_mem : ∀ a ∈ A, ∀ b, b ∈ orb a ↔ b ∈ MulAction.orbit K a) (φ : α → ℝ) :
    ∑ a ∈ A, (∑ b ∈ orb a, φ b) / ((orb a).card : ℝ) = ∑ b ∈ A, φ b := by
  classical
  have hsymm : ∀ a b : α, b ∈ MulAction.orbit K a ↔ a ∈ MulAction.orbit K b := fun a b ↦
    ⟨fun ⟨k, hk⟩ ↦ ⟨k⁻¹, by dsimp only at hk ⊢; rw [← hk, inv_smul_smul]⟩,
     fun ⟨k, hk⟩ ↦ ⟨k⁻¹, by dsimp only at hk ⊢; rw [← hk, inv_smul_smul]⟩⟩
  have horb_eq : ∀ {a b : α}, a ∈ A → b ∈ A → b ∈ orb a → orb a = orb b := fun {a b} ha hb hab ↦ by
    ext c
    rw [horb_mem a ha c, horb_mem b hb c]
    have hset : MulAction.orbit K a = MulAction.orbit K b :=
      (MulAction.orbit_eq_iff.mpr ((horb_mem a ha b).mp hab)).symm
    rw [hset]
  calc ∑ a ∈ A, (∑ b ∈ orb a, φ b) / ((orb a).card : ℝ)
      = ∑ a ∈ A, ∑ b ∈ A, if b ∈ orb a then φ b / ((orb a).card : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Finset.sum_div, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext b
        simp only [Finset.mem_filter, iff_and_self]
        exact fun hb ↦ horb_sub a ha hb
    _ = ∑ b ∈ A, ∑ a ∈ A, if b ∈ orb a then φ b / ((orb a).card : ℝ) else 0 := Finset.sum_comm
    _ = ∑ b ∈ A, ∑ a ∈ A, if a ∈ orb b then φ b / ((orb b).card : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun b hb ↦ Finset.sum_congr rfl fun a ha ↦ ?_
        by_cases h : b ∈ orb a
        · have h' : a ∈ orb b := (horb_mem b hb a).mpr ((hsymm a b).mp ((horb_mem a ha b).mp h))
          have h1 : (if b ∈ orb a then φ b / ((orb a).card : ℝ) else 0) =
              φ b / ((orb a).card : ℝ) := by simp only [h, ↓reduceIte]
          have h2 : (if a ∈ orb b then φ b / ((orb b).card : ℝ) else 0) =
              φ b / ((orb b).card : ℝ) := by simp only [h', ↓reduceIte]
          rw [h1, h2, horb_eq ha hb h]
        · have h' : a ∉ orb b := fun h0 ↦
            h ((horb_mem a ha b).mpr ((hsymm a b).mpr ((horb_mem b hb a).mp h0)))
          simp only [h, h', ↓reduceIte]
    _ = ∑ b ∈ A, ((orb b).card : ℝ) * (φ b / ((orb b).card : ℝ)) := by
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        rw [← Finset.sum_filter]
        have hf : A.filter (fun a ↦ a ∈ orb b) = orb b := by
          ext a
          simp only [Finset.mem_filter, and_iff_right_iff_imp]
          exact fun ha ↦ horb_sub b hb ha
        rw [hf, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ b ∈ A, φ b := by
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        have hmem : b ∈ orb b := (horb_mem b hb b).mpr (MulAction.mem_orbit_self b)
        have hpos : ((orb b).card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨b, hmem⟩).ne'
        exact mul_div_cancel₀ _ hpos

/-- Cauchy-Schwarz inequality for a finite symmetric positive semidefinite quadratic form. -/
private lemma psd_cauchy_schwarz {m : ℕ} (B : Fin m → Fin m → ℝ)
    (hsym : ∀ i j, B i j = B j i)
    (hpsd : ∀ c : Fin m → ℝ, 0 ≤ ∑ i : Fin m, ∑ j : Fin m, c i * c j * B i j)
    (a b : Fin m → ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, a i * b j * B i j) ^ 2 ≤
      (∑ i : Fin m, ∑ j : Fin m, a i * a j * B i j) *
        (∑ i : Fin m, ∑ j : Fin m, b i * b j * B i j) := by
  let QA : ℝ := ∑ i : Fin m, ∑ j : Fin m, a i * a j * B i j
  let QB : ℝ := ∑ i : Fin m, ∑ j : Fin m, b i * b j * B i j
  let AB : ℝ := ∑ i : Fin m, ∑ j : Fin m, a i * b j * B i j
  have hBA : ∑ i : Fin m, ∑ j : Fin m, b i * a j * B i j = AB := by
    dsimp only [AB]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym j i]; ring
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * QA + 2 * t * AB + QB := by
    intro t
    have h0 := hpsd (fun i ↦ t * a i + b i)
    have hexp : ∑ i : Fin m, ∑ j : Fin m, (t * a i + b i) * (t * a j + b j) * B i j =
        t ^ 2 * QA + t * AB + t * (∑ i : Fin m, ∑ j : Fin m, b i * a j * B i j) + QB := by
      have hterm : ∀ i j : Fin m, (t * a i + b i) * (t * a j + b j) * B i j =
          t ^ 2 * (a i * a j * B i j) + t * (a i * b j * B i j) +
            t * (b i * a j * B i j) + b i * b j * B i j := fun i j ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    rw [hexp, hBA] at h0
    linarith
  have hQA_nonneg : 0 ≤ QA := hpsd a
  rcases eq_or_lt_of_le hQA_nonneg with hQA0 | hQApos
  · have hAB0 : AB = 0 := by
      by_contra hne
      have h1 := hquad (-(QB + 1) / (2 * AB))
      rw [← hQA0, mul_zero, zero_add] at h1
      have heq : 2 * (-(QB + 1) / (2 * AB)) * AB = -(QB + 1) := by
        field_simp [hne]
      linarith
    change AB ^ 2 ≤ QA * QB
    rw [hAB0, ← hQA0]; norm_num
  · have h1 := hquad (-AB / QA)
    have heq : (-AB / QA) ^ 2 * QA + 2 * (-AB / QA) * AB + QB = (QA * QB - AB ^ 2) / QA := by
      field_simp [hQApos.ne']; ring
    rw [heq] at h1
    have h2 : 0 ≤ QA * QB - AB ^ 2 := by
      have := mul_nonneg h1 hQApos.le
      rwa [div_mul_cancel₀ _ hQApos.ne'] at this
    linarith

/-- Averaged pair-orbit functional over basepoints `w ∈ T`. -/
private noncomputable def pairAvg {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    (H : Subgroup (G ≃g G)) (hw : V → H) (T : Finset V) (F : V → V → ℝ) (x y : V) : ℝ :=
  ∑ w ∈ T,
    (∑ z ∈ tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y], F (z 0) (z 1)) /
      ((tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y]).card : ℝ)

/-- Unimodularly averaged correlation kernel `Φ_g(x, y)`. -/
private noncomputable def phiKernel {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    (H : Subgroup (G ≃g G)) (x₀ : V) (hw : V → H) (M : ℕ) (g : V → ℝ) (x y : V) : ℝ :=
  pairAvg hΔ hconn H hw (ballFinset hΔ (M + G.dist x₀ x) x₀) (fun u v ↦ g u * g v) x y

/-- Centered kernel `K_g(x, y) = Φ_g(x, y) - Φ_g(x, x₀) - Φ_g(x₀, y) + Φ_g(x₀, x₀)`. -/
private noncomputable def centeredKernel {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ)
    (hconn : G.Connected) (H : Subgroup (G ≃g G)) (x₀ : V) (hw : V → H) (M : ℕ) (g : V → ℝ)
    (x y : V) : ℝ :=
  phiKernel hΔ hconn H x₀ hw M g x y - phiKernel hΔ hconn H x₀ hw M g x x₀ -
    phiKernel hΔ hconn H x₀ hw M g x₀ y + phiKernel hΔ hconn H x₀ hw M g x₀ x₀

/-- `pairAvg` of `g u * g v` is independent of `T` once `T ⊇ B(M + d(x₀, x), x₀)`. -/
private lemma phiKernel_eq_pairAvg {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    {H : Subgroup (G ≃g G)} {x₀ : V} {hw : V → H} (hhw : ∀ w, hw w • x₀ = w)
    {M : ℕ} {g : V → ℝ} (hsupp : ∀ x, x ∉ ballFinset hΔ M x₀ → g x = 0)
    (x y : V) {T : Finset V} (hT : ballFinset hΔ (M + G.dist x₀ x) x₀ ⊆ T) :
    phiKernel hΔ hconn H x₀ hw M g x y = pairAvg hΔ hconn H hw T (fun u v ↦ g u * g v) x y := by
  unfold phiKernel pairAvg
  refine Finset.sum_subset hT fun w _ hw_not ↦ ?_
  have hnum0 :
      ∑ z ∈ tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y], g (z 0) * g (z 1) = 0 := by
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    rcases (mem_tupleOrbitFinset hΔ hconn H).mp hz with ⟨⟨s, hs⟩, rfl⟩
    have h0 : ((⟨s, hs⟩ : MulAction.stabilizer H w) • (![hw w • x, hw w • y] : Fin 2 → V)) 0 =
        s • (hw w • x) := rfl
    dsimp only
    rw [h0]
    have hnotM : s • (hw w • x) ∉ ballFinset hΔ M x₀ := by
      intro hmem
      apply hw_not
      rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
        ← (hconn x₀ (s • (hw w • x))).coe_dist_eq_edist] at hmem
      have hd1 : G.dist x₀ (s • (hw w • x)) ≤ M := by exact_mod_cast hmem
      have hd2 : G.dist (s • (hw w • x)) w = G.dist x₀ x := by
        have hsw : s.1 w = w := hs
        have hhw' : (hw w).1 x₀ = w := hhw w
        calc G.dist (s.1 ((hw w).1 x)) w = G.dist (s.1 ((hw w).1 x)) (s.1 w) := by rw [hsw]
          _ = G.dist ((hw w).1 x) w := s.1.dist_eq _ _
          _ = G.dist ((hw w).1 x) ((hw w).1 x₀) := by rw [hhw']
          _ = G.dist x x₀ := (hw w).1.dist_eq _ _
          _ = G.dist x₀ x := G.dist_comm
      rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
        ← (hconn x₀ w).coe_dist_eq_edist]
      have htri := hconn.dist_triangle (u := x₀) (v := s • (hw w • x)) (w := w)
      exact Nat.cast_le.mpr (by omega)
    rw [hsupp _ hnotM, zero_mul]
  rw [hnum0, zero_div]

/-- Symmetry `phiKernel x y = phiKernel y x`. -/
private lemma phiKernel_symm {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    {H : Subgroup (G ≃g G)} {x₀ : V} {hw : V → H} (hhw : ∀ w, hw w • x₀ = w)
    {M : ℕ} {g : V → ℝ} (hsupp : ∀ x, x ∉ ballFinset hΔ M x₀ → g x = 0) (x y : V) :
    phiKernel hΔ hconn H x₀ hw M g x y = phiKernel hΔ hconn H x₀ hw M g y x := by
  let T := ballFinset hΔ (M + max (G.dist x₀ x) (G.dist x₀ y)) x₀
  rw [phiKernel_eq_pairAvg hΔ hconn hhw hsupp x y (T := T)
      (ballFinset_mono hΔ (Nat.add_le_add_left (le_max_left _ _) M) x₀),
    phiKernel_eq_pairAvg hΔ hconn hhw hsupp y x (T := T)
      (ballFinset_mono hΔ (Nat.add_le_add_left (le_max_right _ _) M) x₀)]
  unfold pairAvg
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  let π : (Fin 2 → V) → (Fin 2 → V) := fun z ↦ ![z 1, z 0]
  have hπ : ∀ (k : MulAction.stabilizer H w) (z : Fin 2 → V), π (k • z) = k • π z := by
    intro k z; ext i; fin_cases i <;> rfl
  have hπ0 : π ![hw w • x, hw w • y] = ![hw w • y, hw w • x] := by
    ext i; fin_cases i <;> rfl
  have havg := orbit_avg_comp_eq (K := MulAction.stabilizer H w) π hπ ![hw w • x, hw w • y]
    (tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y])
    (tupleOrbitFinset hΔ hconn H w ![hw w • y, hw w • x])
    (fun z ↦ mem_tupleOrbitFinset hΔ hconn H)
    (fun z ↦ by rw [hπ0]; exact mem_tupleOrbitFinset hΔ hconn H)
    (fun z ↦ g (z 0) * g (z 1))
  rw [← havg]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ by dsimp only [π]; simp [mul_comm]

/-- Positive semidefiniteness of `phiKernel`. -/
private lemma phiKernel_psd {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    {H : Subgroup (G ≃g G)} {x₀ : V} {hw : V → H} (hhw : ∀ w, hw w • x₀ = w)
    {M : ℕ} {g : V → ℝ} (hsupp : ∀ x, x ∉ ballFinset hΔ M x₀ → g x = 0)
    {m : ℕ} (p : Fin m → V) (c : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, c i * c j * phiKernel hΔ hconn H x₀ hw M g (p i) (p j) := by
  let R := M + Finset.univ.sup (fun i : Fin m ↦ G.dist x₀ (p i))
  let T := ballFinset hΔ R x₀
  have hT : ∀ i : Fin m, ballFinset hΔ (M + G.dist x₀ (p i)) x₀ ⊆ T := fun i ↦
    ballFinset_mono hΔ
      (Nat.add_le_add_left (Finset.le_sup (f := fun k : Fin m ↦ G.dist x₀ (p k))
        (Finset.mem_univ i)) M) x₀
  let Ow : V → Finset (Fin m → V) := fun w ↦
    tupleOrbitFinset hΔ hconn H w (fun k : Fin m ↦ hw w • p k)
  have hrew : ∀ i j : Fin m, phiKernel hΔ hconn H x₀ hw M g (p i) (p j) =
      ∑ w ∈ T, (∑ z ∈ Ow w, g (z i) * g (z j)) / ((Ow w).card : ℝ) := by
    intro i j
    rw [phiKernel_eq_pairAvg hΔ hconn hhw hsupp (p i) (p j) (hT i)]
    unfold pairAvg
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    let π : (Fin m → V) → (Fin 2 → V) := fun z ↦ ![z i, z j]
    have hπ : ∀ (k : MulAction.stabilizer H w) (z : Fin m → V), π (k • z) = k • π z := by
      intro k z; ext idx; fin_cases idx <;> rfl
    have hπ0 : π (fun k : Fin m ↦ hw w • p k) = ![hw w • p i, hw w • p j] := by
      ext idx; fin_cases idx <;> rfl
    exact (orbit_avg_comp_eq (K := MulAction.stabilizer H w) π hπ (fun k : Fin m ↦ hw w • p k)
      (Ow w)
      (tupleOrbitFinset hΔ hconn H w ![hw w • p i, hw w • p j])
      (fun z ↦ mem_tupleOrbitFinset hΔ hconn H)
      (fun z ↦ by rw [hπ0]; exact mem_tupleOrbitFinset hΔ hconn H)
      (fun z ↦ g (z 0) * g (z 1))).symm
  have htotal : ∑ i : Fin m, ∑ j : Fin m, c i * c j * phiKernel hΔ hconn H x₀ hw M g (p i) (p j) =
      ∑ w ∈ T, (∑ z ∈ Ow w, (∑ i : Fin m, c i * g (z i)) ^ 2) / ((Ow w).card : ℝ) := by
    calc ∑ i : Fin m, ∑ j : Fin m, c i * c j * phiKernel hΔ hconn H x₀ hw M g (p i) (p j)
        = ∑ i : Fin m, ∑ j : Fin m, ∑ w ∈ T,
            c i * c j * ((∑ z ∈ Ow w, g (z i) * g (z j)) / ((Ow w).card : ℝ)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hrew i j, Finset.mul_sum]
      _ = ∑ i : Fin m, ∑ w ∈ T, ∑ j : Fin m,
            c i * c j * ((∑ z ∈ Ow w, g (z i) * g (z j)) / ((Ow w).card : ℝ)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ w ∈ T, ∑ i : Fin m, ∑ j : Fin m,
            c i * c j * ((∑ z ∈ Ow w, g (z i) * g (z j)) / ((Ow w).card : ℝ)) :=
          Finset.sum_comm
      _ = ∑ w ∈ T, (∑ z ∈ Ow w, (∑ i : Fin m, c i * g (z i)) ^ 2) / ((Ow w).card : ℝ) := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          have hpull : ∀ i j : Fin m,
              c i * c j * ((∑ z ∈ Ow w, g (z i) * g (z j)) / ((Ow w).card : ℝ)) =
                (∑ z ∈ Ow w, (c i * g (z i)) * (c j * g (z j))) / ((Ow w).card : ℝ) := by
            intro i j
            rw [mul_div_assoc', Finset.mul_sum]
            congr 1; exact Finset.sum_congr rfl fun z _ ↦ by ring
          simp_rw [hpull, ← Finset.sum_div]
          congr 1
          calc ∑ i : Fin m, ∑ j : Fin m, ∑ z ∈ Ow w, (c i * g (z i)) * (c j * g (z j))
              = ∑ i : Fin m, ∑ z ∈ Ow w, ∑ j : Fin m, (c i * g (z i)) * (c j * g (z j)) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            _ = ∑ z ∈ Ow w, ∑ i : Fin m, ∑ j : Fin m, (c i * g (z i)) * (c j * g (z j)) :=
                Finset.sum_comm
            _ = ∑ z ∈ Ow w, (∑ i : Fin m, c i * g (z i)) ^ 2 := by
                refine Finset.sum_congr rfl fun z _ ↦ ?_
                rw [sq, Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
  rw [htotal]
  exact Finset.sum_nonneg fun w _ ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Nat.cast_nonneg _)

/-- Unimodular difference-square representation of `Φ_g(x, x) - 2 Φ_g(x, y) + Φ_g(y, y)`. -/
private lemma phiKernel_diff_sq_eq {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected)
    {H : Subgroup (G ≃g G)} (hunim : IsUnimodularAction H) {x₀ : V}
    {hw : V → H} (hhw : ∀ w, hw w • x₀ = w) {M : ℕ} {g : V → ℝ}
    (hsupp : ∀ x, x ∉ ballFinset hΔ M x₀ → g x = 0)
    (x y : V) (ku : V → H) (hku : ∀ u, ku u • x = u) :
    phiKernel hΔ hconn H x₀ hw M g x x - 2 * phiKernel hΔ hconn H x₀ hw M g x y +
        phiKernel hΔ hconn H x₀ hw M g y y =
      ∑ u ∈ ballFinset hΔ (M + G.dist x y) x₀,
        (∑ v ∈ stabOrbitFinset hΔ hconn H u (ku u • y), (g u - g v) ^ 2) /
          (stabilizerOrbitCard H u (ku u • y) : ℝ) := by
  let S := ballFinset hΔ (M + G.dist x y) x₀
  let T := ballFinset hΔ (M + G.dist x y + G.dist x₀ x + G.dist x₀ y) x₀
  have hTx : ballFinset hΔ (M + G.dist x₀ x) x₀ ⊆ T := ballFinset_mono hΔ (by omega) x₀
  have hTy : ballFinset hΔ (M + G.dist x₀ y) x₀ ⊆ T := ballFinset_mono hΔ (by omega) x₀
  rw [phiKernel_eq_pairAvg hΔ hconn hhw hsupp x x hTx,
    phiKernel_eq_pairAvg hΔ hconn hhw hsupp x y hTx,
    phiKernel_eq_pairAvg hΔ hconn hhw hsupp y y hTy]
  have hcomb : pairAvg hΔ hconn H hw T (fun u v ↦ g u * g v) x x -
      2 * pairAvg hΔ hconn H hw T (fun u v ↦ g u * g v) x y +
      pairAvg hΔ hconn H hw T (fun u v ↦ g u * g v) y y =
      pairAvg hΔ hconn H hw T (fun u v ↦ (g u - g v) ^ 2) x y := by
    unfold pairAvg
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    let π0 : (Fin 2 → V) → (Fin 2 → V) := fun z ↦ ![z 0, z 0]
    let π1 : (Fin 2 → V) → (Fin 2 → V) := fun z ↦ ![z 1, z 1]
    have hπ0 : ∀ (k : MulAction.stabilizer H w) (z : Fin 2 → V), π0 (k • z) = k • π0 z := by
      intro k z; ext i; fin_cases i <;> rfl
    have hπ1 : ∀ (k : MulAction.stabilizer H w) (z : Fin 2 → V), π1 (k • z) = k • π1 z := by
      intro k z; ext i; fin_cases i <;> rfl
    have havg0 := orbit_avg_comp_eq (K := MulAction.stabilizer H w) π0 hπ0 ![hw w • x, hw w • y]
      (tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y])
      (tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • x])
      (fun z ↦ mem_tupleOrbitFinset hΔ hconn H)
      (fun z ↦ by
        have : π0 ![hw w • x, hw w • y] = ![hw w • x, hw w • x] := by ext i; fin_cases i <;> rfl
        rw [this]; exact mem_tupleOrbitFinset hΔ hconn H)
      (fun z ↦ g (z 0) * g (z 1))
    have havg1 := orbit_avg_comp_eq (K := MulAction.stabilizer H w) π1 hπ1 ![hw w • x, hw w • y]
      (tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y])
      (tupleOrbitFinset hΔ hconn H w ![hw w • y, hw w • y])
      (fun z ↦ mem_tupleOrbitFinset hΔ hconn H)
      (fun z ↦ by
        have : π1 ![hw w • x, hw w • y] = ![hw w • y, hw w • y] := by ext i; fin_cases i <;> rfl
        rw [this]; exact mem_tupleOrbitFinset hΔ hconn H)
      (fun z ↦ g (z 0) * g (z 1))
    rw [← havg0, ← havg1]
    let Ow := tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y]
    rw [mul_div_assoc', ← sub_div, ← add_div]
    congr 1
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun z _ ↦ by dsimp only [π0, π1]; simp; ring
  rw [hcomb]
  unfold pairAvg
  refine unimodular_pair_orbit_avg_eq hΔ hconn hunim x₀ x y hw hhw ku hku S T ?_
    (fun u v ↦ (g u - g v) ^ 2) ?_
  · intro u hu z hz
    rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
      ← (hconn x₀ u).coe_dist_eq_edist] at hu
    rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
      ← (hconn u z).coe_dist_eq_edist] at hz
    have h1 : G.dist x₀ u ≤ M + G.dist x y := by exact_mod_cast hu
    have h2 : G.dist u z ≤ G.dist x₀ x := by exact_mod_cast hz
    rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm, ← (hconn x₀ z).coe_dist_eq_edist]
    exact Nat.cast_le.mpr ((hconn.dist_triangle (v := u)).trans (by omega))
  · intro a hne
    by_contra hnot
    have hnot_u : a • x ∉ ballFinset hΔ M x₀ :=
      fun h ↦ hnot (ballFinset_mono hΔ (Nat.le_add_right M _) x₀ h)
    have hnot_v : a • y ∉ ballFinset hΔ M x₀ := by
      intro hv
      apply hnot
      rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
        ← (hconn x₀ (a • y)).coe_dist_eq_edist] at hv
      have h1 : G.dist x₀ (a • y) ≤ M := by exact_mod_cast hv
      have h2 : G.dist (a • y) (a • x) = G.dist x y := by
        change G.dist (a.1 y) (a.1 x) = G.dist x y
        rw [a.1.dist_eq y x, G.dist_comm]
      rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
        ← (hconn x₀ (a • x)).coe_dist_eq_edist]
      exact Nat.cast_le.mpr ((hconn.dist_triangle (v := a • y)).trans (by omega))
    exact hne (by rw [hsupp _ hnot_u, hsupp _ hnot_v]; ring)

/-- Quantitative bounds on `centeredKernel` for a unit-Dirichlet-energy function `g`. -/
private lemma centeredKernel_bounds [G.LocallyFinite] {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ)
    (hconn : G.Connected) {H : Subgroup (G ≃g G)} (hpre : MulAction.IsPretransitive H V)
    (hunim : IsUnimodularAction H) {x₀ : V} {hw : V → H} (hhw : ∀ w, hw w • x₀ = w)
    {M : ℕ} {g : V → ℝ} (hsupp : ∀ x, x ∉ ballFinset hΔ M x₀ → g x = 0)
    (hE : dirichletEnergy G (ballFinset hΔ (M + 1) x₀) g = 1) :
    (∀ y, centeredKernel hΔ hconn H x₀ hw M g x₀ y = 0) ∧
    (∀ y, 0 ≤ centeredKernel hΔ hconn H x₀ hw M g y y) ∧
    (∀ x y, |centeredKernel hΔ hconn H x₀ hw M g x y| ≤
      (G.dist x₀ x : ℝ) * (G.dist x₀ y : ℝ)) ∧
    (∀ x x' y, G.Adj x x' →
      |centeredKernel hΔ hconn H x₀ hw M g x y - centeredKernel hΔ hconn H x₀ hw M g x' y| ≤
        (G.dist x₀ y : ℝ)) ∧
    (∑ y ∈ G.neighborFinset x₀, centeredKernel hΔ hconn H x₀ hw M g y y = 1) := by
  classical
  let Φ := phiKernel hΔ hconn H x₀ hw M g
  let K := centeredKernel hΔ hconn H x₀ hw M g
  let Q : V → V → ℝ := fun a b ↦ Φ a a - 2 * Φ a b + Φ b b
  have hΦsym : ∀ a b, Φ a b = Φ b a := phiKernel_symm hΔ hconn hhw hsupp
  have hQ_nonneg : ∀ a b, 0 ≤ Q a b := fun a b ↦ by
    have h := phiKernel_psd hΔ hconn hhw hsupp (m := 2) ![a, b] ![1, -1]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      at h
    have hsym := hΦsym b a
    dsimp only [Q, Φ] at h ⊢; linarith
  have hQ_adj : ∀ a b, G.Adj a b → Q a b ≤ 1 := by
    intro a b hadj
    choose ku hku using fun u ↦ hpre.exists_smul_eq a u
    have hdiff := phiKernel_diff_sq_eq hΔ hconn hunim hhw hsupp a b ku hku
    have hd1 : G.dist a b = 1 := by
      have hle : G.dist a b ≤ 1 := G.dist_le (Walk.cons hadj Walk.nil)
      have hne : a ≠ b := hadj.ne
      have hpos : 0 < G.dist a b := Nat.pos_of_ne_zero fun h0 ↦ hne (hconn.dist_eq_zero_iff.mp h0)
      omega
    rw [hd1] at hdiff
    change Q a b = _ at hdiff
    rw [hdiff, ← hE]
    rw [dirichletEnergy_def]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    have hcard_ge1 : (1 : ℝ) ≤ (stabilizerOrbitCard H u (ku u • b) : ℝ) :=
      Nat.one_le_cast.mpr (stabilizerOrbitCard_pos hΔ hconn H u (ku u • b))
    have hdiv_le : (∑ v ∈ stabOrbitFinset hΔ hconn H u (ku u • b), (g u - g v) ^ 2) /
        (stabilizerOrbitCard H u (ku u • b) : ℝ) ≤
        ∑ v ∈ stabOrbitFinset hΔ hconn H u (ku u • b), (g u - g v) ^ 2 :=
      div_le_self (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hcard_ge1
    refine hdiv_le.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun v hv ↦ ?_)
      (fun _ _ _ ↦ sq_nonneg _))
    rcases (mem_stabOrbitFinset hΔ hconn H).mp hv with ⟨⟨s, hs⟩, rfl⟩
    rw [mem_neighborFinset]
    have h1 : G.Adj ((ku u).1 a) ((ku u).1 b) := (ku u).1.map_rel_iff.mpr hadj
    have hku' : (ku u).1 a = u := hku u
    rw [hku'] at h1
    have h2 : G.Adj (s.1 u) (s.1 ((ku u).1 b)) := s.1.map_rel_iff.mpr h1
    have hs' : s.1 u = u := hs
    rwa [hs'] at h2
  have hQ_tri : ∀ a b c, Real.sqrt (Q a c) ≤ Real.sqrt (Q a b) + Real.sqrt (Q b c) := by
    intro a b c
    let p : Fin 3 → V := ![a, b, c]
    have hcs := psd_cauchy_schwarz (fun i j : Fin 3 ↦ Φ (p i) (p j))
      (fun i j ↦ hΦsym (p i) (p j))
      (fun v ↦ phiKernel_psd hΔ hconn hhw hsupp p v) ![1, -1, 0] ![0, 1, -1]
    simp only [Fin.sum_univ_three, p, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hcs
    have h1 : Φ b a = Φ a b := hΦsym b a
    have h2 : Φ c a = Φ a c := hΦsym c a
    have h3 : Φ c b = Φ b c := hΦsym c b
    set cross := Φ a b - Φ a c - Φ b b + Φ b c
    have hcs' : cross ^ 2 ≤ Q a b * Q b c := by
      rw [h1, h2, h3] at hcs
      have hL : (1 * 0 * Φ a a + 1 * 1 * Φ a b + 1 * -1 * Φ a c +
          (-1 * 0 * Φ a b + -1 * 1 * Φ b b + -1 * -1 * Φ b c) +
          (0 * 0 * Φ a c + 0 * 1 * Φ b c + 0 * -1 * Φ c c)) = cross := by
        dsimp only [cross]; ring
      have hR1 : (1 * 1 * Φ a a + 1 * -1 * Φ a b + 1 * 0 * Φ a c +
          (-1 * 1 * Φ a b + -1 * -1 * Φ b b + -1 * 0 * Φ b c) +
          (0 * 1 * Φ a c + 0 * -1 * Φ b c + 0 * 0 * Φ c c)) = Q a b := by
        dsimp only [Q]; ring
      have hR2 : (0 * 0 * Φ a a + 0 * 1 * Φ a b + 0 * -1 * Φ a c +
          (1 * 0 * Φ a b + 1 * 1 * Φ b b + 1 * -1 * Φ b c) +
          (-1 * 0 * Φ a c + -1 * 1 * Φ b c + -1 * -1 * Φ c c)) = Q b c := by
        dsimp only [Q]; ring
      rwa [hL, hR1, hR2] at hcs
    have hcross_le : cross ≤ Real.sqrt (Q a b) * Real.sqrt (Q b c) := by
      rw [← Real.sqrt_mul (hQ_nonneg a b)]
      exact (le_abs_self cross).trans (Real.abs_le_sqrt hcs')
    have hQac_eq : Q a c = Q a b + 2 * cross + Q b c := by dsimp only [Q, cross]; linarith
    have hsq_le : Q a c ≤ (Real.sqrt (Q a b) + Real.sqrt (Q b c)) ^ 2 := by
      rw [add_sq, Real.sq_sqrt (hQ_nonneg a b), Real.sq_sqrt (hQ_nonneg b c)]
      linarith
    exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))
  have hQ_dist : ∀ a b, Q a b ≤ (G.dist a b : ℝ) ^ 2 := by
    intro a b
    have hsqrt : Real.sqrt (Q a b) ≤ (G.dist a b : ℝ) := by
      obtain ⟨p, hp⟩ := exists_isGeodesicList hconn a b
      have hlen : p.length = G.dist a b + 1 := hp.1
      have hwalk : ∀ k (hk : k < p.length),
          Real.sqrt (Q (p[0]'(by omega)) (p[k]'hk)) ≤ (k : ℝ) := by
        intro k
        induction k with
        | zero =>
          intro _; have h0 : Q (p[0]'(by omega)) (p[0]'(by omega)) = 0 := by dsimp only [Q]; ring
          rw [h0, Real.sqrt_zero]; norm_num
        | succ k ih =>
          intro hk
          have htri := hQ_tri (p[0]'(by omega)) (p[k]'(by omega)) (p[k + 1]'hk)
          have hadj : G.Adj (p[k]'(by omega)) (p[k + 1]'hk) := hp.2.2.2 k (by omega)
          have hstep : Real.sqrt (Q (p[k]'(by omega)) (p[k + 1]'hk)) ≤ 1 := by
            simpa using Real.sqrt_le_sqrt (hQ_adj _ _ hadj)
          have hk' := ih (by omega)
          push_cast; linarith
      have hp0 : p[0]'(by omega) = a := by
        have hhead := hp.2.1
        cases p with
        | nil => simp at hhead
        | cons u l => simpa using hhead
      have hplast : p[G.dist a b]'(by rw [hlen]; omega) = b := by
        have hlast := hp.2.2.1
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hlast
        have hidx : p.length - 1 = G.dist a b := by omega
        simpa [hidx] using Option.some.inj hlast
      have hres := hwalk (G.dist a b) (by rw [hlen]; omega)
      rwa [hp0, hplast] at hres
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2
    rwa [Real.sq_sqrt (hQ_nonneg a b)] at hsq
  have hK_diag : ∀ y, K y y = Q x₀ y := fun y ↦ by
    have hsym := hΦsym y x₀
    dsimp only [K, Q, centeredKernel, Φ] at hsym ⊢; linarith
  have hK_x0 : ∀ y, K x₀ y = 0 := fun y ↦ by dsimp only [K, centeredKernel, Φ]; ring
  have hK_nonneg : ∀ y, 0 ≤ K y y := fun y ↦ by rw [hK_diag y]; exact hQ_nonneg x₀ y
  have hK_abs : ∀ x y, |K x y| ≤ (G.dist x₀ x : ℝ) * (G.dist x₀ y : ℝ) := by
    intro x y
    let p : Fin 3 → V := ![x, y, x₀]
    have hcs := psd_cauchy_schwarz (fun i j : Fin 3 ↦ Φ (p i) (p j))
      (fun i j ↦ hΦsym (p i) (p j))
      (fun v ↦ phiKernel_psd hΔ hconn hhw hsupp p v) ![1, 0, -1] ![0, 1, -1]
    simp only [Fin.sum_univ_three, p, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hcs
    have h1 : Φ x x₀ = Φ x₀ x := hΦsym x x₀
    have h2 : Φ y x₀ = Φ x₀ y := hΦsym y x₀
    have hcs' : (K x y) ^ 2 ≤ Q x₀ x * Q x₀ y := by
      rw [h1, h2] at hcs
      have hL : (1 * 0 * Φ x x + 1 * 1 * Φ x y + 1 * -1 * Φ x₀ x +
          (0 * 0 * Φ y x + 0 * 1 * Φ y y + 0 * -1 * Φ x₀ y) +
          (-1 * 0 * Φ x₀ x + -1 * 1 * Φ x₀ y + -1 * -1 * Φ x₀ x₀)) = K x y := by
        change _ = Φ x y - Φ x x₀ - Φ x₀ y + Φ x₀ x₀; rw [h1]; ring
      have hR1 : (1 * 1 * Φ x x + 1 * 0 * Φ x y + 1 * -1 * Φ x₀ x +
          (0 * 1 * Φ y x + 0 * 0 * Φ y y + 0 * -1 * Φ x₀ y) +
          (-1 * 1 * Φ x₀ x + -1 * 0 * Φ x₀ y + -1 * -1 * Φ x₀ x₀)) = Q x₀ x := by
        dsimp only [Q]; ring
      have hR2 : (0 * 0 * Φ x x + 0 * 1 * Φ x y + 0 * -1 * Φ x₀ x +
          (1 * 0 * Φ y x + 1 * 1 * Φ y y + 1 * -1 * Φ x₀ y) +
          (-1 * 0 * Φ x₀ x + -1 * 1 * Φ x₀ y + -1 * -1 * Φ x₀ x₀)) = Q x₀ y := by
        dsimp only [Q]; ring
      rwa [hL, hR1, hR2] at hcs
    have hbound : (K x y) ^ 2 ≤ ((G.dist x₀ x : ℝ) * (G.dist x₀ y : ℝ)) ^ 2 := by
      rw [mul_pow]
      exact hcs'.trans (mul_le_mul (hQ_dist x₀ x) (hQ_dist x₀ y) (hQ_nonneg x₀ y) (sq_nonneg _))
    exact (Real.abs_le_sqrt hbound).trans_eq (Real.sqrt_sq (by positivity))
  have hK_lip : ∀ x x' y, G.Adj x x' → |K x y - K x' y| ≤ (G.dist x₀ y : ℝ) := by
    intro x x' y hadj
    let p : Fin 4 → V := ![x, x', y, x₀]
    have hcs := psd_cauchy_schwarz (fun i j : Fin 4 ↦ Φ (p i) (p j))
      (fun i j ↦ hΦsym (p i) (p j))
      (fun v ↦ phiKernel_psd hΔ hconn hhw hsupp p v) ![1, -1, 0, 0] ![0, 0, 1, -1]
    simp only [Fin.sum_univ_four, p, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at hcs
    have h1 : Φ x' x = Φ x x' := hΦsym x' x
    have h2 : Φ y x₀ = Φ x₀ y := hΦsym y x₀
    have hcs' : (K x y - K x' y) ^ 2 ≤ Q x x' * Q x₀ y := by
      rw [h1, h2] at hcs
      have hL : (1 * 0 * Φ x x + 1 * 0 * Φ x x' + 1 * 1 * Φ x y + 1 * -1 * Φ x x₀ +
          (-1 * 0 * Φ x x' + -1 * 0 * Φ x' x' + -1 * 1 * Φ x' y + -1 * -1 * Φ x' x₀) +
          (0 * 0 * Φ y x + 0 * 0 * Φ y x' + 0 * 1 * Φ y y + 0 * -1 * Φ x₀ y) +
          (0 * 0 * Φ x₀ x + 0 * 0 * Φ x₀ x' + 0 * 1 * Φ x₀ y + 0 * -1 * Φ x₀ x₀)) =
          K x y - K x' y := by
        change _ = (Φ x y - Φ x x₀ - Φ x₀ y + Φ x₀ x₀) - (Φ x' y - Φ x' x₀ - Φ x₀ y + Φ x₀ x₀)
        ring
      have hR1 : (1 * 1 * Φ x x + 1 * -1 * Φ x x' + 1 * 0 * Φ x y + 1 * 0 * Φ x x₀ +
          (-1 * 1 * Φ x x' + -1 * -1 * Φ x' x' + -1 * 0 * Φ x' y + -1 * 0 * Φ x' x₀) +
          (0 * 1 * Φ y x + 0 * -1 * Φ y x' + 0 * 0 * Φ y y + 0 * 0 * Φ x₀ y) +
          (0 * 1 * Φ x₀ x + 0 * -1 * Φ x₀ x' + 0 * 0 * Φ x₀ y + 0 * 0 * Φ x₀ x₀)) = Q x x' := by
        dsimp only [Q]; ring
      have hR2 : (0 * 0 * Φ x x + 0 * 0 * Φ x x' + 0 * 1 * Φ x y + 0 * -1 * Φ x x₀ +
          (0 * 0 * Φ x x' + 0 * 0 * Φ x' x' + 0 * 1 * Φ x' y + 0 * -1 * Φ x' x₀) +
          (1 * 0 * Φ y x + 1 * 0 * Φ y x' + 1 * 1 * Φ y y + 1 * -1 * Φ x₀ y) +
          (-1 * 0 * Φ x₀ x + -1 * 0 * Φ x₀ x' + -1 * 1 * Φ x₀ y + -1 * -1 * Φ x₀ x₀)) =
          Q x₀ y := by
        dsimp only [Q]; ring
      rwa [hL, hR1, hR2] at hcs
    have hbound : (K x y - K x' y) ^ 2 ≤ (G.dist x₀ y : ℝ) ^ 2 := by
      have hmul := mul_le_mul (hQ_adj x x' hadj) (hQ_dist x₀ y) (hQ_nonneg x₀ y) zero_le_one
      linarith
    exact (Real.abs_le_sqrt hbound).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))
  have htrace : ∑ y ∈ G.neighborFinset x₀, K y y = 1 := by
    have hterm : ∀ y ∈ G.neighborFinset x₀,
        K y y = ∑ u ∈ ballFinset hΔ (M + 1) x₀,
          (∑ v ∈ stabOrbitFinset hΔ hconn H u (hw u • y), (g u - g v) ^ 2) /
            ((stabOrbitFinset hΔ hconn H u (hw u • y)).card : ℝ) := by
      intro y hy
      have hadj : G.Adj x₀ y := (mem_neighborFinset G x₀ y).mp hy
      have hd1 : G.dist x₀ y = 1 := by
        have hle : G.dist x₀ y ≤ 1 := G.dist_le (Walk.cons hadj Walk.nil)
        have hpos : 0 < G.dist x₀ y :=
          Nat.pos_of_ne_zero fun h0 ↦ hadj.ne (hconn.dist_eq_zero_iff.mp h0)
        omega
      rw [hK_diag y]
      have hdiff := phiKernel_diff_sq_eq hΔ hconn hunim hhw hsupp x₀ y hw hhw
      rw [hd1] at hdiff
      change Q x₀ y = _ at hdiff
      rw [hdiff]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [card_stabOrbitFinset]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm, ← hE]
    rw [dirichletEnergy_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hbij : ∑ y ∈ G.neighborFinset x₀,
        (∑ v ∈ stabOrbitFinset hΔ hconn H u (hw u • y), (g u - g v) ^ 2) /
          ((stabOrbitFinset hΔ hconn H u (hw u • y)).card : ℝ) =
        ∑ a ∈ G.neighborFinset u,
          (∑ v ∈ stabOrbitFinset hΔ hconn H u a, (g u - g v) ^ 2) /
            ((stabOrbitFinset hΔ hconn H u a).card : ℝ) := by
      refine Finset.sum_bij (fun y _ ↦ hw u • y) (fun y hy ↦ ?_)
        (fun y₁ _ y₂ _ h ↦ MulAction.injective (hw u) h) (fun a ha ↦ ?_) (fun _ _ ↦ rfl)
      · rw [mem_neighborFinset] at hy ⊢
        have h1 : G.Adj ((hw u).1 x₀) ((hw u).1 y) := (hw u).1.map_rel_iff.mpr hy
        have hu' : (hw u).1 x₀ = u := hhw u
        rwa [hu'] at h1
      · refine ⟨(hw u)⁻¹ • a, ?_, smul_inv_smul _ _⟩
        rw [mem_neighborFinset] at ha ⊢
        have h1 : G.Adj ((hw u)⁻¹.1 u) ((hw u)⁻¹.1 a) := (hw u)⁻¹.1.map_rel_iff.mpr ha
        have hinv : (hw u)⁻¹ • u = x₀ := inv_smul_eq_iff.mpr (hhw u).symm
        change G.Adj ((hw u)⁻¹ • u) ((hw u)⁻¹ • a) at h1
        rwa [hinv] at h1
    rw [hbij]
    refine sum_orbit_avg_eq_sum (K := MulAction.stabilizer H u) (G.neighborFinset u)
      (fun a ↦ stabOrbitFinset hΔ hconn H u a) (fun a ha v hv ↦ ?_)
      (fun _ _ v ↦ mem_stabOrbitFinset hΔ hconn H) (fun v ↦ (g u - g v) ^ 2)
    rcases (mem_stabOrbitFinset hΔ hconn H).mp hv with ⟨⟨s, hs⟩, rfl⟩
    rw [mem_neighborFinset] at ha ⊢
    have h1 : G.Adj (s.1 u) (s.1 a) := s.1.map_rel_iff.mpr ha
    have hs' : s.1 u = u := hs
    rwa [hs'] at h1
  exact ⟨hK_x0, hK_nonneg, hK_abs, hK_lip, htrace⟩

/-- Single-basepoint neighbor-sum identity for pair-orbit averages via 3-tuple orbit fibers. -/
private lemma neighbor_sum_tupleOrbit_avg_eq [G.LocallyFinite] {Δ : ℕ} (hΔ : G.HasBoundedDegree Δ)
    (hconn : G.Connected) {H : Subgroup (G ≃g G)} (w : V) (hw : V → H) (g : V → ℝ) (x y : V) :
    ∑ x' ∈ G.neighborFinset x,
      (∑ z ∈ tupleOrbitFinset hΔ hconn H w ![hw w • x', hw w • y], g (z 0) * g (z 1)) /
        ((tupleOrbitFinset hΔ hconn H w ![hw w • x', hw w • y]).card : ℝ) =
    (∑ p ∈ tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y],
      (∑ u' ∈ G.neighborFinset (p 0), g u') * g (p 1)) /
      ((tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y]).card : ℝ) := by
  classical
  let Sw := MulAction.stabilizer H w
  let O2 := tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • y]
  have hterm : ∀ x' ∈ G.neighborFinset x,
      (∑ z ∈ tupleOrbitFinset hΔ hconn H w ![hw w • x', hw w • y], g (z 0) * g (z 1)) /
        ((tupleOrbitFinset hΔ hconn H w ![hw w • x', hw w • y]).card : ℝ) =
      (∑ p ∈ O2,
        ((∑ z ∈ (tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • x', hw w • y]).filter
            (fun z ↦ (![z 0, z 2] : Fin 2 → V) = p), g (z 1)) /
          (((tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • x', hw w • y]).filter
            (fun z ↦ (![z 0, z 2] : Fin 2 → V) = p)).card : ℝ)) * g (p 1)) /
        (O2.card : ℝ) := by
    intro x' _
    let O3 := tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • x', hw w • y]
    let π12 : (Fin 3 → V) → (Fin 2 → V) := fun z ↦ ![z 1, z 2]
    have hπ12 : ∀ (k : Sw) (z : Fin 3 → V), π12 (k • z) = k • π12 z := by
      intro k z; ext i; fin_cases i <;> rfl
    have havg12 := orbit_avg_comp_eq (K := Sw) π12 hπ12 ![hw w • x, hw w • x', hw w • y]
      O3 (tupleOrbitFinset hΔ hconn H w ![hw w • x', hw w • y])
      (fun z ↦ mem_tupleOrbitFinset hΔ hconn H)
      (fun z ↦ by
        have : π12 ![hw w • x, hw w • x', hw w • y] = ![hw w • x', hw w • y] := by
          ext i; fin_cases i <;> rfl
        rw [this]; exact mem_tupleOrbitFinset hΔ hconn H)
      (fun z ↦ g (z 0) * g (z 1))
    rw [← havg12]
    let π02 : (Fin 3 → V) → (Fin 2 → V) := fun z ↦ ![z 0, z 2]
    have hπ02 : ∀ (k : Sw) (z : Fin 3 → V), π02 (k • z) = k • π02 z := by
      intro k z; ext i; fin_cases i <;> rfl
    have hmaps : ∀ z ∈ O3, π02 z ∈ O2 := fun z hz ↦ by
      rcases (mem_tupleOrbitFinset hΔ hconn H).mp hz with ⟨k, rfl⟩
      refine (mem_tupleOrbitFinset hΔ hconn H).mpr ⟨k, ?_⟩
      ext i; fin_cases i <;> rfl
    have hfib_eq : ∀ p ∈ O2, (O3.filter fun z ↦ π02 z = p).card =
        (O3.filter fun z ↦ π02 z = ![hw w • x, hw w • y]).card := by
      intro p hp
      rcases (mem_tupleOrbitFinset hΔ hconn H).mp hp with ⟨k, rfl⟩
      refine Finset.card_bij (fun z _ ↦ k⁻¹ • z) (fun z hz ↦ ?_)
        (fun _ _ _ _ h ↦ MulAction.injective k⁻¹ h) (fun z hz ↦ ?_)
      · simp only [Finset.mem_filter] at hz ⊢
        refine ⟨(mem_tupleOrbitFinset hΔ hconn H).mpr ?_, ?_⟩
        · rcases (mem_tupleOrbitFinset hΔ hconn H).mp hz.1 with ⟨m, rfl⟩
          exact ⟨k⁻¹ * m, by dsimp only; rw [mul_smul]⟩
        · rw [hπ02, hz.2, inv_smul_smul]
      · simp only [Finset.mem_filter] at hz
        refine ⟨k • z, Finset.mem_filter.mpr ⟨(mem_tupleOrbitFinset hΔ hconn H).mpr ?_, ?_⟩,
          inv_smul_smul k z⟩
        · rcases (mem_tupleOrbitFinset hΔ hconn H).mp hz.1 with ⟨m, rfl⟩
          exact ⟨k * m, by dsimp only; rw [mul_smul]⟩
        · rw [hπ02, hz.2]
    let c := (O3.filter fun z ↦ π02 z = ![hw w • x, hw w • y]).card
    have hc_pos : 0 < c := Finset.card_pos.mpr ⟨![hw w • x, hw w • x', hw w • y],
      Finset.mem_filter.mpr ⟨(mem_tupleOrbitFinset hΔ hconn H).mpr (MulAction.mem_orbit_self _),
        by ext i; fin_cases i <;> rfl⟩⟩
    have hO3card : O3.card = O2.card * c := by
      have hunion : O2.biUnion (fun p ↦ O3.filter fun z ↦ π02 z = p) = O3 := by
        ext z; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hz, _⟩ ↦ hz, fun hz ↦ ⟨π02 z, hmaps z hz, hz, rfl⟩⟩
      calc O3.card = (O2.biUnion (fun p ↦ O3.filter fun z ↦ π02 z = p)).card := by rw [hunion]
        _ = ∑ p ∈ O2, (O3.filter fun z ↦ π02 z = p).card :=
            Finset.card_biUnion fun p₁ _ p₂ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
              hne (h1.symm.trans h2)
        _ = ∑ _ ∈ O2, c := Finset.sum_congr rfl hfib_eq
        _ = O2.card * c := by rw [Finset.sum_const, smul_eq_mul]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, hO3card, mul_comm O2.card c,
      Nat.cast_mul, ← div_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    dsimp only [c]
    rw [← hfib_eq p hp]
    have hval : ∑ z ∈ O3.filter (fun z ↦ π02 z = p), g (π12 z 0) * g (π12 z 1) =
        (∑ z ∈ O3.filter (fun z ↦ π02 z = p), g (z 1)) * g (p 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have h2 : z 2 = p 1 := congrFun (Finset.mem_filter.mp hz).2 1
      dsimp only [π12]; simp [h2]
    rw [hval, mul_div_right_comm]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [← Finset.sum_mul]
  congr 1
  rcases (mem_tupleOrbitFinset hΔ hconn H).mp hp with ⟨sp, hsp⟩
  have hsp0 : sp.1 • (hw w • x) = p 0 := congrFun hsp 0
  have hsp1 : sp.1 • (hw w • y) = p 1 := congrFun hsp 1
  let Kp : Subgroup H :=
    MulAction.stabilizer H w ⊓ MulAction.stabilizer H (p 0) ⊓ MulAction.stabilizer H (p 1)
  let orb : V → Finset V :=
    fun a ↦ (G.neighborFinset (p 0)).filter (fun b ↦ b ∈ MulAction.orbit Kp a)
  have hfib_eq_orb : ∀ x' ∈ G.neighborFinset x,
      ((tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • x', hw w • y]).filter
          (fun z ↦ (![z 0, z 2] : Fin 2 → V) = p)).image (fun z ↦ z 1) =
        orb (sp.1 • (hw w • x')) := by
    intro x' hx'
    ext v
    simp only [Finset.mem_image, Finset.mem_filter, mem_tupleOrbitFinset, orb]
    constructor
    · rintro ⟨z, ⟨⟨t, rfl⟩, h02⟩, hzv⟩
      change t.1 • (hw w • x') = v at hzv
      subst hzv
      have ht0 : t.1 • (hw w • x) = p 0 := congrFun h02 0
      have ht1 : t.1 • (hw w • y) = p 1 := congrFun h02 1
      have hv_adj : t.1 • (hw w • x') ∈ G.neighborFinset (p 0) := by
        rw [mem_neighborFinset] at hx' ⊢
        have h1 : G.Adj ((hw w).1 x) ((hw w).1 x') := (hw w).1.map_rel_iff.mpr hx'
        have h2 : G.Adj (t.1.1 ((hw w).1 x)) (t.1.1 ((hw w).1 x')) := t.1.1.map_rel_iff.mpr h1
        change G.Adj (t.1 • (hw w • x)) (t.1 • (hw w • x')) at h2
        rwa [ht0] at h2
      refine ⟨hv_adj, ⟨⟨t.1 * sp.1⁻¹, ⟨⟨?_, ?_⟩, ?_⟩⟩, ?_⟩⟩
      · change (t.1 * sp.1⁻¹) • w = w
        have hsw : sp.1⁻¹ • w = w := inv_smul_eq_iff.mpr sp.2.symm
        rw [mul_smul, hsw]; exact t.2
      · change (t.1 * sp.1⁻¹) • p 0 = p 0
        have h0inv : sp.1⁻¹ • p 0 = hw w • x := inv_smul_eq_iff.mpr hsp0.symm
        rw [mul_smul, h0inv]; exact ht0
      · change (t.1 * sp.1⁻¹) • p 1 = p 1
        have h1inv : sp.1⁻¹ • p 1 = hw w • y := inv_smul_eq_iff.mpr hsp1.symm
        rw [mul_smul, h1inv]; exact ht1
      · change (t.1 * sp.1⁻¹) • (sp.1 • (hw w • x')) = t.1 • (hw w • x')
        rw [mul_smul, inv_smul_smul]
    · rintro ⟨_, ⟨⟨k, ⟨⟨hkw, hkp0⟩, hkp1⟩⟩, hkv⟩⟩
      change k • (sp.1 • (hw w • x')) = v at hkv
      subst hkv
      let t : Sw := ⟨k * sp.1, by change (k * sp.1) • w = w; rw [mul_smul, sp.2]; exact hkw⟩
      refine ⟨t • ![hw w • x, hw w • x', hw w • y], ⟨⟨t, rfl⟩, ?_⟩, ?_⟩
      · ext i; fin_cases i
        · change (k * sp.1) • (hw w • x) = p 0
          rw [mul_smul, hsp0]; exact hkp0
        · change (k * sp.1) • (hw w • y) = p 1
          rw [mul_smul, hsp1]; exact hkp1
      · change (k * sp.1) • (hw w • x') = k • (sp.1 • (hw w • x'))
        rw [mul_smul]
  have hfib_sum : ∀ x' ∈ G.neighborFinset x,
      (∑ z ∈ (tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • x', hw w • y]).filter
          (fun z ↦ (![z 0, z 2] : Fin 2 → V) = p), g (z 1)) /
        (((tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • x', hw w • y]).filter
          (fun z ↦ (![z 0, z 2] : Fin 2 → V) = p)).card : ℝ) =
      (∑ v ∈ orb (sp.1 • (hw w • x')), g v) / ((orb (sp.1 • (hw w • x'))).card : ℝ) := by
    intro x' hx'
    let F := (tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • x', hw w • y]).filter
      (fun z ↦ (![z 0, z 2] : Fin 2 → V) = p)
    have hinj : ∀ z₁ ∈ F, ∀ z₂ ∈ F, z₁ 1 = z₂ 1 → z₁ = z₂ := by
      intro z₁ hz₁ z₂ hz₂ h1
      have h02₁ := (Finset.mem_filter.mp hz₁).2
      have h02₂ := (Finset.mem_filter.mp hz₂).2
      ext i; fin_cases i
      · exact (congrFun h02₁ 0).trans (congrFun h02₂ 0).symm
      · exact h1
      · exact (congrFun h02₁ 1).trans (congrFun h02₂ 1).symm
    rw [← hfib_eq_orb x' hx', Finset.sum_image hinj, Finset.card_image_of_injOn hinj]
  rw [Finset.sum_congr rfl hfib_sum]
  have hbij : ∑ x' ∈ G.neighborFinset x,
      (∑ v ∈ orb (sp.1 • (hw w • x')), g v) / ((orb (sp.1 • (hw w • x'))).card : ℝ) =
      ∑ a ∈ G.neighborFinset (p 0), (∑ v ∈ orb a, g v) / ((orb a).card : ℝ) := by
    refine Finset.sum_bij (fun x' _ ↦ sp.1 • (hw w • x')) (fun x' hx' ↦ ?_)
      (fun x₁ _ x₂ _ h ↦ MulAction.injective (hw w) (MulAction.injective sp.1 h))
      (fun a ha ↦ ?_) (fun _ _ ↦ rfl)
    · rw [mem_neighborFinset] at hx' ⊢
      have h1 : G.Adj ((hw w).1 x) ((hw w).1 x') := (hw w).1.map_rel_iff.mpr hx'
      have h2 : G.Adj (sp.1.1 ((hw w).1 x)) (sp.1.1 ((hw w).1 x')) := sp.1.1.map_rel_iff.mpr h1
      change G.Adj (sp.1 • (hw w • x)) (sp.1 • (hw w • x')) at h2
      rwa [hsp0] at h2
    · refine ⟨(hw w)⁻¹ • (sp.1⁻¹ • a), ?_, by rw [smul_inv_smul, smul_inv_smul]⟩
      rw [mem_neighborFinset] at ha ⊢
      have h1 : G.Adj (sp.1⁻¹.1 (p 0)) (sp.1⁻¹.1 a) := sp.1⁻¹.1.map_rel_iff.mpr ha
      have h2 : G.Adj ((hw w)⁻¹.1 (sp.1⁻¹.1 (p 0))) ((hw w)⁻¹.1 (sp.1⁻¹.1 a)) :=
        (hw w)⁻¹.1.map_rel_iff.mpr h1
      have hinv : (hw w)⁻¹ • (sp.1⁻¹ • p 0) = x := by
        have h0inv : sp.1⁻¹ • p 0 = hw w • x := inv_smul_eq_iff.mpr hsp0.symm
        rw [h0inv, inv_smul_smul]
      change G.Adj ((hw w)⁻¹ • (sp.1⁻¹ • p 0)) ((hw w)⁻¹ • (sp.1⁻¹ • a)) at h2
      rwa [hinv] at h2
  rw [hbij]
  refine sum_orbit_avg_eq_sum (K := Kp) (G.neighborFinset (p 0)) orb
    (fun _ _ ↦ Finset.filter_subset _ _) (fun a ha b ↦ ?_) g
  simp only [orb, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨⟨k, ⟨⟨_, hkp0⟩, _⟩⟩, rfl⟩
  rw [mem_neighborFinset] at ha ⊢
  have h1 : G.Adj (k.1 (p 0)) (k.1 a) := k.1.map_rel_iff.mpr ha
  change G.Adj (k • p 0) (k • a) at h1
  rwa [hkp0] at h1

/-- Pointwise harmonic-defect bound on the centered averaged kernel `K_g`:
`((I - P)_x K_g(·, y))^2 ≤ ‖(I - P) g‖₂² * K_g(y, y)`. -/
private lemma centeredKernel_laplacian_sq_le [G.LocallyFinite] {Δ D : ℕ}
    (hΔ : G.HasBoundedDegree Δ) (hconn : G.Connected) (hD : 1 ≤ D)
    (hreg : ∀ x : V, G.degree x = D) {H : Subgroup (G ≃g G)}
    (hpre : MulAction.IsPretransitive H V) (hunim : IsUnimodularAction H) {x₀ : V}
    {hw : V → H} (hhw : ∀ w, hw w • x₀ = w) {M : ℕ} {g : V → ℝ}
    (hsupp : ∀ x, x ∉ ballFinset hΔ M x₀ → g x = 0) (x y : V) :
    (laplacianStep G D (fun z ↦ centeredKernel hΔ hconn H x₀ hw M g z y) x) ^ 2 ≤
      (∑ u ∈ ballFinset hΔ (M + 1) x₀, (laplacianStep G D g u) ^ 2) *
        centeredKernel hΔ hconn H x₀ hw M g y y := by
  classical
  let Lg := laplacianStep G D g
  let S := ballFinset hΔ (M + 1) x₀
  let T := ballFinset hΔ (M + 1 + G.dist x₀ x + G.dist x₀ y + G.dist x y) x₀
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hphi_lap : ∀ v : V, G.dist x₀ v ≤ G.dist x₀ y →
      laplacianStep G D (fun z ↦ phiKernel hΔ hconn H x₀ hw M g z v) x =
        pairAvg hΔ hconn H hw T (fun a b ↦ Lg a * g b) x v := by
    intro v _
    have hTx : ballFinset hΔ (M + G.dist x₀ x) x₀ ⊆ T := ballFinset_mono hΔ (by omega) x₀
    have hTx' : ∀ x' ∈ G.neighborFinset x, ballFinset hΔ (M + G.dist x₀ x') x₀ ⊆ T := by
      intro x' hx'
      have hadj : G.Adj x x' := (mem_neighborFinset G x x').mp hx'
      have h1 : G.dist x x' ≤ 1 := G.dist_le (Walk.cons hadj Walk.nil)
      have htri : G.dist x₀ x' ≤ G.dist x₀ x + 1 := (hconn.dist_triangle (v := x)).trans (by omega)
      exact ballFinset_mono hΔ (by omega) x₀
    rw [laplacianStep_eq_avg_diff hD hreg]
    have hsum_eq : ∑ x' ∈ G.neighborFinset x,
        (phiKernel hΔ hconn H x₀ hw M g x v - phiKernel hΔ hconn H x₀ hw M g x' v) =
        ∑ w ∈ T,
          (∑ z ∈ tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • v],
            (∑ u' ∈ G.neighborFinset (z 0), (g (z 0) - g u')) * g (z 1)) /
            ((tupleOrbitFinset hΔ hconn H w ![hw w • x, hw w • v]).card : ℝ) := by
      have hrew : ∀ x' ∈ G.neighborFinset x,
          phiKernel hΔ hconn H x₀ hw M g x v - phiKernel hΔ hconn H x₀ hw M g x' v =
            pairAvg hΔ hconn H hw T (fun a b ↦ g a * g b) x v -
              pairAvg hΔ hconn H hw T (fun a b ↦ g a * g b) x' v := fun x' hx' ↦ by
        rw [phiKernel_eq_pairAvg hΔ hconn hhw hsupp x v hTx,
          phiKernel_eq_pairAvg hΔ hconn hhw hsupp x' v (hTx' x' hx')]
      rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        card_neighborFinset_eq_degree, hreg x]
      unfold pairAvg
      rw [Finset.mul_sum, Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [neighbor_sum_tupleOrbit_avg_eq hΔ hconn w hw g x v, mul_div_assoc', ← sub_div]
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree,
        hreg (z 0)]
      ring
    rw [hsum_eq, Finset.mul_sum]
    unfold pairAvg
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [mul_div_assoc', Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp only [Lg]
    rw [laplacianStep_eq_avg_diff hD hreg g (z 0)]
    ring
  have hK_lap : laplacianStep G D (fun z ↦ centeredKernel hΔ hconn H x₀ hw M g z y) x =
      pairAvg hΔ hconn H hw T (fun a b ↦ Lg a * g b) x y -
        pairAvg hΔ hconn H hw T (fun a b ↦ Lg a * g b) x x₀ := by
    have hlin : laplacianStep G D (fun z ↦ centeredKernel hΔ hconn H x₀ hw M g z y) x =
        laplacianStep G D (fun z ↦ phiKernel hΔ hconn H x₀ hw M g z y) x -
          laplacianStep G D (fun z ↦ phiKernel hΔ hconn H x₀ hw M g z x₀) x := by
      simp only [laplacianStep_eq_avg_diff hD hreg, centeredKernel]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlin, hphi_lap y le_rfl, hphi_lap x₀ (by simp)]
  choose ku hku using fun u ↦ hpre.exists_smul_eq x u
  have hT_sub : ∀ u ∈ S, ballFinset hΔ (G.dist x₀ x) u ⊆ T := by
    intro u hu z hz
    rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
      ← (hconn x₀ u).coe_dist_eq_edist] at hu
    rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
      ← (hconn u z).coe_dist_eq_edist] at hz
    have h1 : G.dist x₀ u ≤ M + 1 := by exact_mod_cast hu
    have h2 : G.dist u z ≤ G.dist x₀ x := by exact_mod_cast hz
    rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm, ← (hconn x₀ z).coe_dist_eq_edist]
    exact Nat.cast_le.mpr ((hconn.dist_triangle (v := u)).trans (by omega))
  have hLg_supp : ∀ u, u ∉ S → Lg u = 0 := laplacianStep_support hΔ hconn D M x₀ hsupp
  have hunim_v : ∀ v : V, pairAvg hΔ hconn H hw T (fun a b ↦ Lg a * g b) x v =
      ∑ u ∈ S, Lg u * ((∑ z ∈ stabOrbitFinset hΔ hconn H u (ku u • v), g z) /
        ((stabOrbitFinset hΔ hconn H u (ku u • v)).card : ℝ)) := by
    intro v
    unfold pairAvg
    rw [unimodular_pair_orbit_avg_eq hΔ hconn hunim x₀ x v hw hhw ku hku S T hT_sub
      (fun a b ↦ Lg a * g b) (fun a hne ↦ by by_contra h; exact hne (by simp [hLg_supp _ h]))]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.mul_sum, mul_div_assoc', card_stabOrbitFinset]
  rw [hK_lap, hunim_v y, hunim_v x₀, ← Finset.sum_sub_distrib]
  let P_u : V → Finset (Fin 2 → V) := fun u ↦ tupleOrbitFinset hΔ hconn H u ![ku u • y, ku u • x₀]
  have hdiff_u : ∀ u ∈ S,
      Lg u * ((∑ z ∈ stabOrbitFinset hΔ hconn H u (ku u • y), g z) /
          ((stabOrbitFinset hΔ hconn H u (ku u • y)).card : ℝ)) -
      Lg u * ((∑ z ∈ stabOrbitFinset hΔ hconn H u (ku u • x₀), g z) /
          ((stabOrbitFinset hΔ hconn H u (ku u • x₀)).card : ℝ)) =
      Lg u * ((∑ z ∈ P_u u, (g (z 0) - g (z 1))) / ((P_u u).card : ℝ)) := by
    intro u _
    rw [← mul_sub]; congr 1
    have h0 := orbit_avg_comp_eq (K := MulAction.stabilizer H u) (fun z : Fin 2 → V ↦ z 0)
      (fun _ _ ↦ rfl) ![ku u • y, ku u • x₀] (P_u u)
      (stabOrbitFinset hΔ hconn H u (ku u • y))
      (fun _ ↦ mem_tupleOrbitFinset hΔ hconn H)
      (fun _ ↦ mem_stabOrbitFinset hΔ hconn H) g
    have h1 := orbit_avg_comp_eq (K := MulAction.stabilizer H u) (fun z : Fin 2 → V ↦ z 1)
      (fun _ _ ↦ rfl) ![ku u • y, ku u • x₀] (P_u u)
      (stabOrbitFinset hΔ hconn H u (ku u • x₀))
      (fun _ ↦ mem_tupleOrbitFinset hΔ hconn H)
      (fun _ ↦ mem_stabOrbitFinset hΔ hconn H) g
    rw [← h0, ← h1, ← sub_div, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl hdiff_u]
  have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq S Lg
    (fun u ↦ (∑ z ∈ P_u u, (g (z 0) - g (z 1))) / ((P_u u).card : ℝ))
  have hcs2 : ∀ u ∈ S,
      ((∑ z ∈ P_u u, (g (z 0) - g (z 1))) / ((P_u u).card : ℝ)) ^ 2 ≤
        (∑ z ∈ P_u u, (g (z 0) - g (z 1)) ^ 2) / ((P_u u).card : ℝ) := by
    intro u _
    have hcard_pos : (0 : ℝ) < ((P_u u).card : ℝ) :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr (tupleOrbitFinset_nonempty hΔ hconn H u _))
    have hsq := sq_sum_le_card_mul_sum_sq (s := P_u u) (f := fun z ↦ g (z 0) - g (z 1))
    rw [div_pow, div_le_div_iff₀ (pow_pos hcard_pos 2) hcard_pos]
    have : ((P_u u).card : ℝ) ^ 2 = ((P_u u).card : ℝ) * ((P_u u).card : ℝ) := sq _
    rw [this]; nlinarith
  have hsum_le_Kyy : ∑ u ∈ S, (∑ z ∈ P_u u, (g (z 0) - g (z 1)) ^ 2) / ((P_u u).card : ℝ) ≤
      centeredKernel hΔ hconn H x₀ hw M g y y := by
    let Sy := ballFinset hΔ (M + G.dist y x₀) x₀
    let Tx := ballFinset hΔ (M + 1 + G.dist y x₀ + G.dist x y) x₀
    have hS_sub_Tx : S ⊆ Tx := ballFinset_mono hΔ (by omega) x₀
    have hTx_sub : ∀ p ∈ Sy, ballFinset hΔ (G.dist x y) p ⊆ Tx := by
      intro p hp z hz
      rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
        ← (hconn x₀ p).coe_dist_eq_edist] at hp
      rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
        ← (hconn p z).coe_dist_eq_edist] at hz
      have h1 : G.dist x₀ p ≤ M + G.dist y x₀ := by exact_mod_cast hp
      have h2 : G.dist p z ≤ G.dist x y := by exact_mod_cast hz
      rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm, ← (hconn x₀ z).coe_dist_eq_edist]
      exact Nat.cast_le.mpr ((hconn.dist_triangle (v := p)).trans (by omega))
    choose kp hkp using fun p ↦ hpre.exists_smul_eq y p
    have hbase_x : ∑ u ∈ Tx, (∑ z ∈ P_u u, (g (z 0) - g (z 1)) ^ 2) / ((P_u u).card : ℝ) =
        ∑ p ∈ Sy, (∑ q ∈ stabOrbitFinset hΔ hconn H p (kp p • x₀), (g p - g q) ^ 2) /
          (stabilizerOrbitCard H p (kp p • x₀) : ℝ) := by
      refine unimodular_pair_orbit_avg_eq hΔ hconn hunim x y x₀ ku hku kp hkp Sy Tx hTx_sub
        (fun a b ↦ (g a - g b) ^ 2) ?_
      intro a hne
      by_contra hnot
      have hnot_u : a • y ∉ ballFinset hΔ M x₀ :=
        fun h ↦ hnot (ballFinset_mono hΔ (Nat.le_add_right M _) x₀ h)
      have hnot_v : a • x₀ ∉ ballFinset hΔ M x₀ := by
        intro hv
        apply hnot
        rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
          ← (hconn x₀ (a • x₀)).coe_dist_eq_edist] at hv
        have h1 : G.dist x₀ (a • x₀) ≤ M := by exact_mod_cast hv
        have h2 : G.dist (a • x₀) (a • y) = G.dist y x₀ := by
          change G.dist (a.1 x₀) (a.1 y) = G.dist y x₀
          rw [a.1.dist_eq x₀ y, G.dist_comm]
        rw [mem_ballFinset, mem_vertexMetricBall, G.edist_comm,
          ← (hconn x₀ (a • y)).coe_dist_eq_edist]
        exact Nat.cast_le.mpr ((hconn.dist_triangle (v := a • x₀)).trans (by omega))
      exact hne (by rw [hsupp _ hnot_u, hsupp _ hnot_v]; ring)
    have hKyy_eq : centeredKernel hΔ hconn H x₀ hw M g y y =
        ∑ p ∈ Sy, (∑ q ∈ stabOrbitFinset hΔ hconn H p (kp p • x₀), (g p - g q) ^ 2) /
          (stabilizerOrbitCard H p (kp p • x₀) : ℝ) := by
      have hsym := phiKernel_symm hΔ hconn hhw hsupp y x₀
      have hdiff := phiKernel_diff_sq_eq hΔ hconn hunim hhw hsupp y x₀ kp hkp
      unfold centeredKernel
      linarith
    calc ∑ u ∈ S, (∑ z ∈ P_u u, (g (z 0) - g (z 1)) ^ 2) / ((P_u u).card : ℝ)
        ≤ ∑ u ∈ Tx, (∑ z ∈ P_u u, (g (z 0) - g (z 1)) ^ 2) / ((P_u u).card : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub_Tx fun _ _ _ ↦
            div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
      _ = centeredKernel hΔ hconn H x₀ hw M g y y := hbase_x.trans hKyy_eq.symm
  refine hcs1.trans (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hcs2).trans hsum_le_Kyy)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- **Existence of a non-constant Lipschitz harmonic function**: for any infinite connected locally
finite graph `G` with a vertex-transitive automorphism subgroup `H ≤ (G ≃g G)` and weakly
polynomial volume growth, there exists a non-constant `f : LipschitzHarmonic G`. -/
theorem exists_nonconst_lipschitzHarmonic_of_weaklyPolynomial [Infinite V] [G.LocallyFinite]
    (hconn : G.Connected) {H : Subgroup (G ≃g G)} (hpre : MulAction.IsPretransitive H V)
    (hweak : G.HasWeaklyPolynomialVolumeGrowth) :
    ∃ f : LipschitzHarmonic G, ∃ x y : V, f.1 x ≠ f.1 y := by
  classical
  obtain ⟨x₀⟩ := (inferInstance : Nonempty V)
  have hvt : G.IsVertexTransitive := fun u v ↦ by
    obtain ⟨h, hh⟩ := hpre.exists_smul_eq u v; exact ⟨h.1, hh⟩
  obtain ⟨Δ, hΔ⟩ := hvt.exists_hasBoundedDegree
  have hunim : IsUnimodularAction H :=
    isUnimodular_of_hasWeaklyPolynomialVolumeGrowth hconn hpre hweak
  let D : ℕ := G.degree x₀
  have hD : 1 ≤ D := degree_pos_of_infinite_connected hconn x₀
  have hreg : ∀ x : V, G.degree x = D := fun x ↦ degree_eq_of_isPretransitive hpre x x₀
  choose hw hhw using fun w ↦ hpre.exists_smul_eq x₀ w
  have hex : ∀ n : ℕ, ∃ (M : ℕ) (g : V → ℝ),
      (∀ x, x ∉ ballFinset hΔ M x₀ → g x = 0) ∧
      dirichletEnergy G (ballFinset hΔ (M + 1) x₀) g = 1 ∧
      ∑ x ∈ ballFinset hΔ (M + 1) x₀, (laplacianStep G D g x) ^ 2 < 1 / ((n : ℝ) + 1) :=
    fun n ↦ exists_almost_harmonic_unit_energy hΔ hconn hD hreg x₀ hweak (by positivity)
  choose Mseq gseq hsupp_seq hE_seq hlap_seq using hex
  let B : V × V → ℝ := fun p ↦ (G.dist x₀ p.1 : ℝ) * (G.dist x₀ p.2 : ℝ)
  let Ω := ∀ p : V × V, Set.Icc (-B p) (B p)
  have hbnd_seq : ∀ n : ℕ,
      (∀ y, centeredKernel hΔ hconn H x₀ hw (Mseq n) (gseq n) x₀ y = 0) ∧
      (∀ y, 0 ≤ centeredKernel hΔ hconn H x₀ hw (Mseq n) (gseq n) y y) ∧
      (∀ x y, |centeredKernel hΔ hconn H x₀ hw (Mseq n) (gseq n) x y| ≤ B (x, y)) ∧
      (∀ x x' y, G.Adj x x' →
        |centeredKernel hΔ hconn H x₀ hw (Mseq n) (gseq n) x y -
          centeredKernel hΔ hconn H x₀ hw (Mseq n) (gseq n) x' y| ≤ (G.dist x₀ y : ℝ)) ∧
      (∑ y ∈ G.neighborFinset x₀, centeredKernel hΔ hconn H x₀ hw (Mseq n) (gseq n) y y = 1) :=
    fun n ↦ centeredKernel_bounds hΔ hconn hpre hunim hhw (hsupp_seq n) (hE_seq n)
  let Kseq : ℕ → Ω := fun n p ↦
    ⟨centeredKernel hΔ hconn H x₀ hw (Mseq n) (gseq n) p.1 p.2,
      abs_le.mp ((hbnd_seq n).2.2.1 p.1 p.2)⟩
  obtain ⟨K, hK⟩ := exists_clusterPt_of_compactSpace (Filter.map Kseq Filter.atTop)
  have hfreq : ∀ (Φ : Ω → ℝ), Continuous Φ → ∀ (ε : ℝ), 0 < ε → ∀ N : ℕ,
      ∃ n ≥ N, |Φ (Kseq n) - Φ K| < ε := by
    intro Φ hΦ ε hε N
    have hmem : Φ ⁻¹' Metric.ball (Φ K) ε ∈ 𝓝 K :=
      hΦ.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (Φ K) hε)
    have hf := Filter.frequently_atTop.mp (mapClusterPt_iff_frequently.mp hK _ hmem) N
    rcases hf with ⟨n, hn, hball⟩
    exact ⟨n, hn, by simpa [Metric.mem_ball, Real.dist_eq] using hball⟩
  have heval_cont : ∀ p : V × V, Continuous (fun ω : Ω ↦ (ω p).1) :=
    fun p ↦ continuous_subtype_val.comp (continuous_apply p)
  have hcont_sum : ∀ (s : Finset V) (f : V → Ω → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun ω : Ω ↦ ∑ i ∈ s, f i ω) := by
    intro s f hf
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have heq : (fun ω : Ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
        funext fun ω ↦ Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hK_x0 : ∀ y : V, (K (x₀, y)).1 = 0 := by
    intro y
    by_contra hne
    have hpos : 0 < |(K (x₀, y)).1| := abs_pos.mpr hne
    obtain ⟨n, _, hlt⟩ := hfreq (fun ω ↦ (ω (x₀, y)).1) (heval_cont (x₀, y)) _ hpos 0
    have h0 : (Kseq n (x₀, y)).1 = 0 := (hbnd_seq n).1 y
    rw [h0, zero_sub, abs_neg] at hlt
    linarith
  have hK_trace : ∑ y ∈ G.neighborFinset x₀, (K (y, y)).1 = 1 := by
    by_contra hne
    have hpos : 0 < |1 - ∑ y ∈ G.neighborFinset x₀, (K (y, y)).1| :=
      abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have hcont : Continuous (fun ω : Ω ↦ ∑ y ∈ G.neighborFinset x₀, (ω (y, y)).1) :=
      hcont_sum (G.neighborFinset x₀) (fun y ω ↦ (ω (y, y)).1) fun y _ ↦ heval_cont (y, y)
    obtain ⟨n, _, hlt⟩ := hfreq _ hcont _ hpos 0
    have h1 : ∑ y ∈ G.neighborFinset x₀, (Kseq n (y, y)).1 = 1 := (hbnd_seq n).2.2.2.2
    rw [h1] at hlt
    linarith
  have hK_lip : ∀ x x' y : V, G.Adj x x' → |(K (x, y)).1 - (K (x', y)).1| ≤ (G.dist x₀ y : ℝ) := by
    intro x x' y hadj
    by_contra hgt
    push Not at hgt
    set ε := |(K (x, y)).1 - (K (x', y)).1| - (G.dist x₀ y : ℝ)
    have hε : 0 < ε := by linarith
    have hcont : Continuous (fun ω : Ω ↦ |(ω (x, y)).1 - (ω (x', y)).1|) :=
      ((heval_cont (x, y)).sub (heval_cont (x', y))).abs
    obtain ⟨n, _, hlt⟩ := hfreq _ hcont ε hε 0
    have hle : |(Kseq n (x, y)).1 - (Kseq n (x', y)).1| ≤ (G.dist x₀ y : ℝ) :=
      (hbnd_seq n).2.2.2.1 x x' y hadj
    have htri := (abs_lt.mp hlt).1
    linarith
  have hK_harm : ∀ y : V, IsHarmonic G (fun x ↦ (K (x, y)).1) := by
    intro y x
    have hL0 : laplacianStep G D (fun z ↦ (K (z, y)).1) x = 0 := by
      by_contra hne
      have hpos : 0 < |laplacianStep G D (fun z ↦ (K (z, y)).1) x| := abs_pos.mpr hne
      set ε := |laplacianStep G D (fun z ↦ (K (z, y)).1) x| / 2
      have hε : 0 < ε := by positivity
      obtain ⟨N, hN⟩ := exists_nat_gt (B (y, y) / ε ^ 2)
      have hcont : Continuous (fun ω : Ω ↦ laplacianStep G D (fun z ↦ (ω (z, y)).1) x) := by
        have heq : (fun ω : Ω ↦ laplacianStep G D (fun z ↦ (ω (z, y)).1) x) =
            fun ω ↦ (1 / (2 * (D : ℝ))) * ∑ z ∈ G.neighborFinset x, ((ω (x, y)).1 - (ω (z, y)).1) :=
          funext fun ω ↦ laplacianStep_eq_avg_diff hD hreg (fun z ↦ (ω (z, y)).1) x
        rw [heq]
        exact continuous_const.mul (hcont_sum (G.neighborFinset x)
          (fun z ω ↦ (ω (x, y)).1 - (ω (z, y)).1)
          fun z _ ↦ (heval_cont (x, y)).sub (heval_cont (z, y)))
      obtain ⟨n, hnN, hlt⟩ := hfreq _ hcont ε hε N
      have hdef := centeredKernel_laplacian_sq_le hΔ hconn hD hreg hpre hunim hhw (hsupp_seq n) x y
      have hKyy_le : centeredKernel hΔ hconn H x₀ hw (Mseq n) (gseq n) y y ≤ B (y, y) :=
        (le_abs_self _).trans ((hbnd_seq n).2.2.1 y y)
      have hKyy_nn : 0 ≤ centeredKernel hΔ hconn H x₀ hw (Mseq n) (gseq n) y y :=
        (hbnd_seq n).2.1 y
      have hsq_lt : (laplacianStep G D (fun z ↦ (Kseq n (z, y)).1) x) ^ 2 < ε ^ 2 := by
        have hstep1 : (laplacianStep G D (fun z ↦ (Kseq n (z, y)).1) x) ^ 2 ≤
            (1 / ((n : ℝ) + 1)) * B (y, y) := by
          have h1 := mul_le_mul (hlap_seq n).le hKyy_le hKyy_nn (by positivity)
          exact hdef.trans h1
        have hstep2 : (1 / ((n : ℝ) + 1)) * B (y, y) < ε ^ 2 := by
          have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hN_le : (N : ℝ) < (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
            linarith
          have hB_lt : B (y, y) < ((n : ℝ) + 1) * ε ^ 2 := by
            have h1 := (div_lt_iff₀ (pow_pos hε 2)).mp (hN.trans hN_le)
            linarith
          rw [one_div, inv_mul_lt_iff₀ hn1]
          linarith
        exact hstep1.trans_lt hstep2
      have habs_n : |laplacianStep G D (fun z ↦ (Kseq n (z, y)).1) x| < ε := by
        have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hε.le] at h1
      have htri : |laplacianStep G D (fun z ↦ (K (z, y)).1) x| ≤
          |laplacianStep G D (fun z ↦ (Kseq n (z, y)).1) x -
            laplacianStep G D (fun z ↦ (K (z, y)).1) x| +
          |laplacianStep G D (fun z ↦ (Kseq n (z, y)).1) x| := by
        have := abs_sub_abs_le_abs_sub
          (laplacianStep G D (fun z ↦ (K (z, y)).1) x)
          (laplacianStep G D (fun z ↦ (Kseq n (z, y)).1) x)
        rw [abs_sub_comm] at this
        linarith
      have h2ε : |laplacianStep G D (fun z ↦ (K (z, y)).1) x| = 2 * ε := by dsimp only [ε]; ring
      linarith
    rw [laplacianStep_eq_avg_diff hD hreg] at hL0
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum0 : ∑ z ∈ G.neighborFinset x, ((K (x, y)).1 - (K (z, y)).1) = 0 :=
      (mul_eq_zero.mp hL0).resolve_left (by positivity)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree,
      sub_eq_zero] at hsum0
    exact hsum0
  obtain ⟨y, _, hy_pos⟩ : ∃ y ∈ G.neighborFinset x₀, 0 < (K (y, y)).1 := by
    by_contra hno
    push Not at hno
    have hle : ∑ y ∈ G.neighborFinset x₀, (K (y, y)).1 ≤ 0 := Finset.sum_nonpos hno
    linarith
  let f : LipschitzHarmonic G :=
    ⟨fun x ↦ (K (x, y)).1, hK_harm y, ⟨(G.dist x₀ y : ℝ), Nat.cast_nonneg _,
      fun u v hadj ↦ hK_lip u v y hadj⟩⟩
  refine ⟨f, x₀, y, ?_⟩
  change (K (x₀, y)).1 ≠ (K (y, y)).1
  rw [hK_x0 y]
  exact hy_pos.ne
end HarmonicExistence

end SimpleGraph
