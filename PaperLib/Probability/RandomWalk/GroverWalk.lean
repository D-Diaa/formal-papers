module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Coined Grover Quantum Walks on Locally Finite Simple Graphs and Sierpinski Recurrence

This module develops the discrete-time coined Grover quantum walk on an arbitrary locally finite
simple graph `G : SimpleGraph V` directly on the directed-dart Hilbert space
`G.GroverHilbert = lp (fun _ : G.Dart ↦ ℂ) 2`, together with first-exit boundary stopping waves,
graph-isomorphism invariance, and the canonical open recurrence conjecture on the infinite double
Sierpinski gasket:

1. **Coined Grover unitary evolution (`groverShift`, `groverCoin`, `groverStep`)**:
   the involutive flip-flop dart-reversal isometry `G.groverShift`, the vertex-local Grover
   diffusion coin isometry `G.groverCoin` on locally finite graphs (well-defined with positive
   denominators via `Adj.degree_pos_left`), and the single-step unitary evolution
   `G.groverStep = G.groverCoin.trans G.groverShift`.
2. **First-exit stopping waves and isomorphism invariance (`groverSurvive`, `groverExitWave`,
   `groverExitProb`, `groverVertexExitProb`, `Iso.mapGroverHilbert`)**:
   orthogonal coordinate projections onto and away from a stopping vertex set `B : Set V`,
   inductive survival and first-exit wave operators for $\tau_B = \inf\{t \ge 1 : X_t \in B\}$,
   the exact telescoping norm identity
   `(∑ m ∈ Finset.range N, ‖G.groverExitWave B (m + 1) ψ‖ ^ 2) + ‖G.groverSurvive B N ψ‖ ^ 2 =`
   `‖ψ‖ ^ 2`, total exit-probability conservation `≤ ‖ψ‖ ^ 2`, and transport of all walk operators
   and exit probabilities along graph isomorphisms `e : G ≃g H`.
3. **Double Sierpinski gasket and recurrence conjecture (`doubleSierpinskiGraph`,
   `GroverSierpinskiRecurrenceConjecture`)**:
   the standard Barlow–Perkins unit-basis infinite double Sierpinski gasket on `ℤ × ℤ`, its local
   finiteness, the canonical open recurrence conjecture asserting that the origin return
   probability across level-`n` bottlenecks tends to `1` as `n → ∞`, and unconditional level-`0`
   base-case theorems under standard Lean axioms (`degree = 4`, origin return probability `0`, and
   nearest-neighbor corner exit probability `1 / 4`).

## Main declarations

* `SimpleGraph.GroverHilbert`, `SimpleGraph.groverShift`, `SimpleGraph.groverCoin`,
  `SimpleGraph.groverStep`.
* `SimpleGraph.groverHitProj`, `SimpleGraph.groverAvoidProj`, `SimpleGraph.groverSurvive`,
  `SimpleGraph.groverExitWave`, `SimpleGraph.sum_norm_sq_groverExitWave_add_survive`,
  `SimpleGraph.summable_norm_sq_groverExitWave`, `SimpleGraph.tsum_norm_sq_groverExitWave_le`,
  `SimpleGraph.groverExitProb`, `SimpleGraph.groverVertexExitProb`.
* `SimpleGraph.Iso.mapGroverHilbert`, `SimpleGraph.Iso.groverExitProb_eq`,
  `SimpleGraph.Iso.groverVertexExitProb_eq`.
* `SimpleGraph.sierpinskiSimplexVerts`, `SimpleGraph.sierpinskiSimplexEdges`,
  `SimpleGraph.doubleSierpinskiVerts`, `SimpleGraph.doubleSierpinskiGraph`,
  `SimpleGraph.instLocallyFiniteDoubleSierpinskiGraph`, `SimpleGraph.doubleSierpinskiOrigin`,
  `SimpleGraph.doubleSierpinskiStepZero`, `SimpleGraph.doubleSierpinskiOriginDart`,
  `SimpleGraph.doubleSierpinskiBoundary`, `SimpleGraph.GroverSierpinskiRecurrenceConjecture`,
  `SimpleGraph.doubleSierpinskiGraph_degree_origin`,
  `SimpleGraph.doubleSierpinskiGraph_groverVertexExitProb_zero_origin`,
  `SimpleGraph.doubleSierpinskiGraph_groverVertexExitProb_zero_stepZero`.

## References

* R. Portugal, *Quantum Walks and Search Algorithms*, 2nd ed., Springer, 2018.
* M. Szegedy, Quantum speed-up of Markov chain based algorithms, *Proc. 45th Annual IEEE Symposium
  on Foundations of Computer Science*, 2004, pp. 32–41.
* M. T. Barlow and E. A. Perkins, Brownian motion on the Sierpinski gasket, *Probab. Theory Relat.
  Fields* 79 (1988), 543–623.
* K. Zhao and W.-S. Yang, Localization of Grover walks on Sierpinski gaskets, *J. Math. Phys.* 63
  (2022), 042201.
-/

public section

open scoped ENNReal

namespace SimpleGraph

/-! ### Private `ℓ²` and Finite-Fiber Helpers -/

section Helpers

private lemma two_toReal_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by
  simp

private lemma norm_sq_eq_tsum {α : Type*} (ψ : lp (fun _ : α ↦ ℂ) 2) :
    ‖ψ‖ ^ 2 = ∑' i : α, ‖ψ i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum two_toReal_pos ψ
  simpa using h

private lemma summable_norm_sq_lp {α : Type*} (ψ : lp (fun _ : α ↦ ℂ) 2) :
    Summable (fun i : α ↦ ‖ψ i‖ ^ 2) := by
  have h := (lp.memℓp ψ).summable two_toReal_pos
  simpa using h

private lemma memℓp_two_of_summable {α : Type*} {f : α → ℂ}
    (hf : Summable (fun i : α ↦ ‖f i‖ ^ 2)) : Memℓp f 2 := by
  apply memℓp_gen
  simpa using hf

private lemma norm_eq_of_norm_sq_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by
  nlinarith [sq_nonneg (a - b)]

private noncomputable def lpCongr {α β : Type*} (σ : α ≃ β) :
    lp (fun _ : α ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : β ↦ ℂ) 2 where
  toFun ψ := ⟨fun b ↦ ψ (σ.symm b), memℓp_two_of_summable <|
    (σ.symm.summable_iff (f := fun a ↦ ‖ψ a‖ ^ 2)).mpr (summable_norm_sq_lp ψ)⟩
  invFun φ := ⟨fun a ↦ φ (σ a), memℓp_two_of_summable <|
    (σ.summable_iff (f := fun b ↦ ‖φ b‖ ^ 2)).mpr (summable_norm_sq_lp φ)⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv ψ := by ext a; simp
  right_inv φ := by ext b; simp
  norm_map' ψ := by
    apply norm_eq_of_norm_sq_eq (norm_nonneg _) (norm_nonneg _)
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    exact σ.symm.tsum_eq (fun a ↦ ‖ψ a‖ ^ 2)

private lemma sum_grover_sq_real {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    ∑ i : ι, ((2 / (Fintype.card ι : ℝ)) * (∑ j : ι, x j) - x i) ^ 2 = ∑ i : ι, x i ^ 2 := by
  by_cases h0 : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp h0
    simp
  · have hn : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
    set S : ℝ := ∑ j : ι, x j
    have hpt : ∀ i : ι, ((2 / (Fintype.card ι : ℝ)) * S - x i) ^ 2 =
        (4 / (Fintype.card ι : ℝ) ^ 2) * S ^ 2 -
          (4 / (Fintype.card ι : ℝ)) * S * x i + x i ^ 2 := fun i ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    change (Fintype.card ι : ℝ) * (4 / (Fintype.card ι : ℝ) ^ 2 * S ^ 2) -
      4 / (Fintype.card ι : ℝ) * S * S + ∑ i : ι, x i ^ 2 = ∑ i : ι, x i ^ 2
    field_simp
    ring

private lemma complex_norm_sq_eq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma sum_grover_norm_sq_complex {ι : Type*} [Fintype ι] (φ : ι → ℂ) :
    ∑ i : ι, ‖(2 / (Fintype.card ι : ℂ)) * (∑ j : ι, φ j) - φ i‖ ^ 2 =
      ∑ i : ι, ‖φ i‖ ^ 2 := by
  have hcast : (2 / (Fintype.card ι : ℂ)) = ((2 / (Fintype.card ι : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  simp_rw [complex_norm_sq_eq_re_im, hcast, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero, Complex.re_sum, Complex.im_sum, Finset.sum_add_distrib]
  rw [sum_grover_sq_real, sum_grover_sq_real]

private lemma grover_involutive_fiber {ι : Type*} [Fintype ι] (φ : ι → ℂ) (i : ι) :
    (2 / (Fintype.card ι : ℂ)) *
        (∑ j : ι, ((2 / (Fintype.card ι : ℂ)) * (∑ k : ι, φ k) - φ j)) -
      ((2 / (Fintype.card ι : ℂ)) * (∑ k : ι, φ k) - φ i) = φ i := by
  have hcard : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have hn : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hcard.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  ring

private def dartSigmaEquiv {V : Type*} (G : SimpleGraph V) :
    G.Dart ≃ Σ v : V, G.neighborSet v where
  toFun d := ⟨d.fst, ⟨d.snd, d.adj⟩⟩
  invFun p := G.dartOfNeighborSet p.1 p.2
  left_inv d := by ext <;> rfl
  right_inv p := by rcases p with ⟨v, ⟨w, hw⟩⟩; rfl

private lemma lp_single_apply_self {α : Type*} [DecidableEq α] (a : α) (c : ℂ) :
    (lp.single 2 a c : lp (fun _ : α ↦ ℂ) 2) a = c := by
  rw [lp.single_apply]
  exact Pi.single_eq_same (M := fun _ : α ↦ ℂ) a c

private lemma lp_single_apply_ne {α : Type*} [DecidableEq α] (a : α) (c : ℂ) {b : α}
    (h : b ≠ a) : (lp.single 2 a c : lp (fun _ : α ↦ ℂ) 2) b = 0 := by
  rw [lp.single_apply]
  exact Pi.single_eq_of_ne (M := fun _ : α ↦ ℂ) h c

end Helpers

/-! ### Section 1: Coined Grover Quantum Walk on a Locally Finite Simple Graph -/

section GroverOperators

variable {V : Type*} (G : SimpleGraph V)

/-- The `ℓ²` Hilbert space of complex amplitudes on the directed darts of `G`. -/
abbrev GroverHilbert : Type _ :=
  lp (fun _ : G.Dart ↦ ℂ) 2

/-- The involutive flip-flop shift isometry on `G.GroverHilbert` reversing every dart. -/
noncomputable def groverShift : G.GroverHilbert ≃ₗᵢ[ℂ] G.GroverHilbert :=
  lpCongr (Dart.symm_involutive (G := G)).toPerm

@[simp, grind =]
theorem groverShift_apply (ψ : G.GroverHilbert) (d : G.Dart) :
    G.groverShift ψ d = ψ d.symm := by
  rfl

@[simp, grind =]
theorem groverShift_symm : G.groverShift.symm = G.groverShift := by
  ext ψ d
  rfl

@[simp, grind =]
theorem groverShift_groverShift (ψ : G.GroverHilbert) :
    G.groverShift (G.groverShift ψ) = ψ := by
  ext d
  simp

@[simp]
theorem groverShift_single [DecidableEq G.Dart] (d : G.Dart) (c : ℂ) :
    G.groverShift (lp.single 2 d c) = lp.single 2 d.symm c := by
  ext d'
  rw [groverShift_apply]
  have hiff : d'.symm = d ↔ d' = d.symm :=
    ⟨fun h ↦ by rw [← h, Dart.symm_symm], fun h ↦ by rw [h, Dart.symm_symm]⟩
  by_cases hd : d' = d.symm
  · subst hd
    rw [Dart.symm_symm, lp_single_apply_self, lp_single_apply_self]
  · have hd' : d'.symm ≠ d := fun h ↦ hd (hiff.mp h)
    rw [lp_single_apply_ne d c hd', lp_single_apply_ne d.symm c hd]

section CoinAndStep

variable [LocallyFinite G]

private noncomputable def groverCoinFun (ψ : G.Dart → ℂ) (d : G.Dart) : ℂ :=
  (2 / (G.degree d.fst : ℂ)) * (∑ w : G.neighborSet d.fst, ψ (G.dartOfNeighborSet d.fst w)) - ψ d

private lemma groverCoinFun_dartOfNeighborSet (ψ : G.Dart → ℂ) (v : V) (w : G.neighborSet v) :
    groverCoinFun G ψ (G.dartOfNeighborSet v w) =
      (2 / (Fintype.card (G.neighborSet v) : ℂ)) *
        (∑ u : G.neighborSet v, ψ (G.dartOfNeighborSet v u)) -
      ψ (G.dartOfNeighborSet v w) := by
  have hfst : (G.dartOfNeighborSet v w).fst = v := rfl
  rw [groverCoinFun, hfst, ← G.card_neighborSet_eq_degree]

private lemma groverCoinFun_involutive (ψ : G.Dart → ℂ) (d : G.Dart) :
    groverCoinFun G (groverCoinFun G ψ) d = ψ d := by
  have hd : d = G.dartOfNeighborSet d.fst ⟨d.snd, d.adj⟩ := by ext <;> rfl
  conv_lhs => rw [hd]
  rw [groverCoinFun_dartOfNeighborSet]
  simp_rw [groverCoinFun_dartOfNeighborSet]
  exact grover_involutive_fiber (fun u : G.neighborSet d.fst ↦ ψ (G.dartOfNeighborSet d.fst u))
    ⟨d.snd, d.adj⟩

private lemma summable_and_tsum_groverCoinFun (ψ : G.GroverHilbert) :
    Summable (fun d : G.Dart ↦ ‖groverCoinFun G ψ d‖ ^ 2) ∧
      (∑' d : G.Dart, ‖groverCoinFun G ψ d‖ ^ 2) = ∑' d : G.Dart, ‖ψ d‖ ^ 2 := by
  have hψ_sig : Summable (fun p : Σ v : V, G.neighborSet v ↦
      ‖ψ (G.dartOfNeighborSet p.1 p.2)‖ ^ 2) :=
    ((dartSigmaEquiv G).symm.summable_iff (f := fun d ↦ ‖ψ d‖ ^ 2)).mpr (summable_norm_sq_lp ψ)
  have hψ_fib : Summable (fun v : V ↦ ∑' w : G.neighborSet v,
      ‖ψ (G.dartOfNeighborSet v w)‖ ^ 2) :=
    ((summable_sigma_of_nonneg (fun _ ↦ sq_nonneg _)).mp hψ_sig).2
  have hfib_eq : ∀ v : V,
      (∑' w : G.neighborSet v, ‖groverCoinFun G ψ (G.dartOfNeighborSet v w)‖ ^ 2) =
        ∑' w : G.neighborSet v, ‖ψ (G.dartOfNeighborSet v w)‖ ^ 2 := by
    intro v
    rw [tsum_fintype, tsum_fintype]
    simp_rw [groverCoinFun_dartOfNeighborSet]
    exact sum_grover_norm_sq_complex (fun w ↦ ψ (G.dartOfNeighborSet v w))
  have hcoin_sig : Summable (fun p : Σ v : V, G.neighborSet v ↦
      ‖groverCoinFun G ψ (G.dartOfNeighborSet p.1 p.2)‖ ^ 2) := by
    refine (summable_sigma_of_nonneg (fun _ ↦ sq_nonneg _)).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
    simpa only [hfib_eq] using hψ_fib
  have hcoin : Summable (fun d : G.Dart ↦ ‖groverCoinFun G ψ d‖ ^ 2) :=
    ((dartSigmaEquiv G).symm.summable_iff
      (f := fun d ↦ ‖groverCoinFun G ψ d‖ ^ 2)).mp hcoin_sig
  refine ⟨hcoin, ?_⟩
  rw [← (dartSigmaEquiv G).symm.tsum_eq, ← (dartSigmaEquiv G).symm.tsum_eq]
  change (∑' p : Σ v : V, G.neighborSet v,
      ‖groverCoinFun G ψ (G.dartOfNeighborSet p.1 p.2)‖ ^ 2) =
    ∑' p : Σ v : V, G.neighborSet v, ‖ψ (G.dartOfNeighborSet p.1 p.2)‖ ^ 2
  rw [hcoin_sig.tsum_sigma' (fun _ ↦ Summable.of_finite),
    hψ_sig.tsum_sigma' (fun _ ↦ Summable.of_finite)]
  exact tsum_congr hfib_eq

/-- The vertex-local Grover diffusion coin linear isometry equivalence on `G.GroverHilbert`. -/
noncomputable def groverCoin : G.GroverHilbert ≃ₗᵢ[ℂ] G.GroverHilbert where
  toFun ψ := ⟨groverCoinFun G ψ, memℓp_two_of_summable (summable_and_tsum_groverCoinFun G ψ).1⟩
  invFun ψ := ⟨groverCoinFun G ψ, memℓp_two_of_summable (summable_and_tsum_groverCoinFun G ψ).1⟩
  map_add' ψ₁ ψ₂ := by
    ext d
    simp only [lp.coeFn_add, Pi.add_apply, groverCoinFun, Finset.sum_add_distrib]
    ring
  map_smul' c ψ := by
    ext d
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, groverCoinFun,
      ← Finset.mul_sum]
    ring
  left_inv ψ := by ext d; exact groverCoinFun_involutive G ψ d
  right_inv ψ := by ext d; exact groverCoinFun_involutive G ψ d
  norm_map' ψ := by
    apply norm_eq_of_norm_sq_eq (norm_nonneg _) (norm_nonneg _)
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    exact (summable_and_tsum_groverCoinFun G ψ).2

@[simp, grind =]
theorem groverCoin_apply (ψ : G.GroverHilbert) (d : G.Dart) :
    G.groverCoin ψ d =
      (2 / (G.degree d.fst : ℂ)) *
        (∑ w : G.neighborSet d.fst, ψ (G.dartOfNeighborSet d.fst w)) - ψ d := by
  rfl

@[simp, grind =]
theorem groverCoin_symm : G.groverCoin.symm = G.groverCoin := by
  rfl

@[simp, grind =]
theorem groverCoin_groverCoin (ψ : G.GroverHilbert) :
    G.groverCoin (G.groverCoin ψ) = ψ :=
  G.groverCoin.symm_apply_apply ψ

/-- Evaluation of the Grover diffusion coin on a basis dart vector `lp.single 2 d₀ c`. -/
theorem groverCoin_single [DecidableEq V] (d₀ : G.Dart) (c : ℂ) (d : G.Dart) :
    G.groverCoin (lp.single 2 d₀ c) d =
      if d.fst = d₀.fst then
        (if d = d₀ then (2 / (G.degree d₀.fst : ℂ) - 1) * c
        else (2 / (G.degree d₀.fst : ℂ)) * c)
      else 0 := by
  rw [groverCoin_apply]
  split_ifs with hfst hd
  · subst hd
    have hsum : (∑ w : G.neighborSet d.fst,
        (lp.single 2 d c : G.GroverHilbert) (G.dartOfNeighborSet d.fst w)) = c := by
      let w₀ : G.neighborSet d.fst := ⟨d.snd, d.adj⟩
      have hw₀ : G.dartOfNeighborSet d.fst w₀ = d := by ext <;> rfl
      rw [Finset.sum_eq_single w₀]
      · rw [hw₀, lp_single_apply_self]
      · intro w _ hne
        have hd_ne : G.dartOfNeighborSet d.fst w ≠ d := by
          intro heq
          apply hne
          ext
          exact congrArg (fun x : G.Dart ↦ x.snd) (heq.trans hw₀.symm)
        exact lp_single_apply_ne d c hd_ne
      · intro habs; exact absurd (Finset.mem_univ w₀) habs
    rw [hsum, lp_single_apply_self]
    ring
  · have hsum : (∑ w : G.neighborSet d.fst,
        (lp.single 2 d₀ c : G.GroverHilbert) (G.dartOfNeighborSet d.fst w)) = c := by
      let w₀ : G.neighborSet d.fst := ⟨d₀.snd, hfst ▸ d₀.adj⟩
      have hw₀ : G.dartOfNeighborSet d.fst w₀ = d₀ := by
        ext
        · exact hfst
        · rfl
      rw [Finset.sum_eq_single w₀]
      · rw [hw₀, lp_single_apply_self]
      · intro w _ hne
        have hd_ne : G.dartOfNeighborSet d.fst w ≠ d₀ := by
          intro heq
          apply hne
          ext
          exact congrArg (fun x : G.Dart ↦ x.snd) (heq.trans hw₀.symm)
        exact lp_single_apply_ne d₀ c hd_ne
      · intro habs; exact absurd (Finset.mem_univ w₀) habs
    rw [hsum, hfst, lp_single_apply_ne d₀ c hd, sub_zero]
  · have hd : d ≠ d₀ := fun h ↦ hfst (congrArg (fun x : G.Dart ↦ x.fst) h)
    have hsum : (∑ w : G.neighborSet d.fst,
        (lp.single 2 d₀ c : G.GroverHilbert) (G.dartOfNeighborSet d.fst w)) = 0 := by
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hne : G.dartOfNeighborSet d.fst w ≠ d₀ := by
        intro h
        have h1 : (G.dartOfNeighborSet d.fst w).fst = d₀.fst :=
          congrArg (fun x : G.Dart ↦ x.fst) h
        exact hfst h1
      exact lp_single_apply_ne d₀ c hne
    rw [hsum, lp_single_apply_ne d₀ c hd, mul_zero, sub_zero]

/-- One step of the coined Grover quantum walk `U = S ∘ C` on `G.GroverHilbert`. -/
noncomputable def groverStep : G.GroverHilbert ≃ₗᵢ[ℂ] G.GroverHilbert :=
  G.groverCoin.trans G.groverShift

theorem groverStep_def : G.groverStep = G.groverCoin.trans G.groverShift := by
  rfl

@[simp, grind =]
theorem groverStep_apply (ψ : G.GroverHilbert) :
    G.groverStep ψ = G.groverShift (G.groverCoin ψ) := by
  rfl

/-- Explicit transition amplitude of a single Grover walk step from a basis dart `d₀` to `d`. -/
theorem groverStep_single_apply [DecidableEq V] (d₀ : G.Dart) (c : ℂ) (d : G.Dart) :
    G.groverStep (lp.single 2 d₀ c) d =
      if d.snd = d₀.fst then
        (if d.symm = d₀ then (2 / (G.degree d₀.fst : ℂ) - 1) * c
        else (2 / (G.degree d₀.fst : ℂ)) * c)
      else 0 := by
  rw [groverStep_apply, groverShift_apply, groverCoin_single, Dart.fst_symm]

end CoinAndStep

end GroverOperators

/-! ### Section 2: First-Exit Stopping Waves, Telescoping Identity, and Isomorphism Invariance -/

section FirstExit

variable {V : Type*} (G : SimpleGraph V)

private noncomputable def maskDartCLM (P : G.Dart → Prop) :
    G.GroverHilbert →L[ℂ] G.GroverHilbert := by
  classical
  refine LinearMap.mkContinuous
    { toFun := fun ψ ↦ ⟨fun d ↦ if P d then ψ d else 0,
        (lp.memℓp ψ).mono' (fun d ↦ by split_ifs <;> simp)⟩
      map_add' := fun ψ₁ ψ₂ ↦ by
        ext d
        simp only [lp.coeFn_add, Pi.add_apply]
        change (if P d then ψ₁ d + ψ₂ d else 0) =
          (if P d then ψ₁ d else 0) + (if P d then ψ₂ d else 0)
        split_ifs <;> simp
      map_smul' := fun c ψ ↦ by
        ext d
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        change (if P d then c * ψ d else 0) = c * (if P d then ψ d else 0)
        split_ifs <;> simp }
    1 (fun ψ ↦ ?_)
  rw [one_mul]
  let φ : G.GroverHilbert := ⟨fun d ↦ if P d then ψ d else 0,
    (lp.memℓp ψ).mono' (fun d ↦ by split_ifs <;> simp)⟩
  have hle : (∑' d : G.Dart, ‖φ d‖ ^ 2) ≤ ∑' d : G.Dart, ‖ψ d‖ ^ 2 := by
    refine Summable.tsum_le_tsum (fun d ↦ ?_) (summable_norm_sq_lp φ) (summable_norm_sq_lp ψ)
    change ‖if P d then ψ d else 0‖ ^ 2 ≤ ‖ψ d‖ ^ 2
    split_ifs <;> simp
  have hsq : ‖φ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_tsum, norm_sq_eq_tsum]
    exact hle
  change ‖φ‖ ≤ ‖ψ‖
  nlinarith [norm_nonneg ψ, norm_nonneg φ]

/-- Coordinate projection onto darts whose initial vertex lies in the stopping set `B`. -/
noncomputable def groverHitProj (B : Set V) : G.GroverHilbert →L[ℂ] G.GroverHilbert :=
  maskDartCLM G (fun d ↦ d.fst ∈ B)

/-- Coordinate projection onto darts whose initial vertex lies outside the stopping set `B`. -/
noncomputable def groverAvoidProj (B : Set V) : G.GroverHilbert →L[ℂ] G.GroverHilbert :=
  maskDartCLM G (fun d ↦ d.fst ∉ B)

@[simp]
theorem groverHitProj_apply (B : Set V) (ψ : G.GroverHilbert) (d : G.Dart)
    [inst : Decidable (d.fst ∈ B)] :
    G.groverHitProj B ψ d = if d.fst ∈ B then ψ d else 0 := by
  have h : inst = Classical.propDecidable (d.fst ∈ B) := Subsingleton.elim _ _
  subst h
  rfl

theorem groverHitProj_apply_of_mem {B : Set V} (ψ : G.GroverHilbert) {d : G.Dart}
    (hd : d.fst ∈ B) : G.groverHitProj B ψ d = ψ d := by
  classical simp [hd]

theorem groverHitProj_apply_of_notMem {B : Set V} (ψ : G.GroverHilbert) {d : G.Dart}
    (hd : d.fst ∉ B) : G.groverHitProj B ψ d = 0 := by
  classical simp [hd]

@[simp]
theorem groverAvoidProj_apply (B : Set V) (ψ : G.GroverHilbert) (d : G.Dart)
    [Decidable (d.fst ∈ B)] :
    G.groverAvoidProj B ψ d = if d.fst ∈ B then 0 else ψ d := by
  change @ite ℂ (d.fst ∉ B) (Classical.propDecidable _) (ψ d) 0 =
    if d.fst ∈ B then 0 else ψ d
  by_cases hd : d.fst ∈ B <;> simp [hd]

theorem groverAvoidProj_apply_of_mem {B : Set V} (ψ : G.GroverHilbert) {d : G.Dart}
    (hd : d.fst ∈ B) : G.groverAvoidProj B ψ d = 0 := by
  classical simp [hd]

theorem groverAvoidProj_apply_of_notMem {B : Set V} (ψ : G.GroverHilbert) {d : G.Dart}
    (hd : d.fst ∉ B) : G.groverAvoidProj B ψ d = ψ d := by
  classical simp [hd]

/-- Orthogonal norm decomposition of any state across `groverHitProj` and `groverAvoidProj`. -/
theorem norm_sq_groverHitProj_add_avoidProj (B : Set V) (ψ : G.GroverHilbert) :
    ‖G.groverHitProj B ψ‖ ^ 2 + ‖G.groverAvoidProj B ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  classical
  rw [norm_sq_eq_tsum, norm_sq_eq_tsum, norm_sq_eq_tsum,
    ← (summable_norm_sq_lp (G.groverHitProj B ψ)).tsum_add
      (summable_norm_sq_lp (G.groverAvoidProj B ψ))]
  refine tsum_congr fun d ↦ ?_
  by_cases hd : d.fst ∈ B <;> simp [hd]

section StoppingEvolution

variable [LocallyFinite G]

/-- Survival wave operator after `m` steps avoiding the stopping set `B` at times `1, …, m`. -/
noncomputable def groverSurvive (B : Set V) : ℕ → G.GroverHilbert →L[ℂ] G.GroverHilbert
  | 0 => ContinuousLinearMap.id ℂ G.GroverHilbert
  | m + 1 => (G.groverAvoidProj B).comp
      (G.groverStep.toLinearIsometry.toContinuousLinearMap.comp (groverSurvive B m))

@[simp, grind =]
theorem groverSurvive_zero (B : Set V) :
    G.groverSurvive B 0 = ContinuousLinearMap.id ℂ G.GroverHilbert := by
  rfl

@[simp, grind =]
theorem groverSurvive_succ (B : Set V) (m : ℕ) :
    G.groverSurvive B (m + 1) =
      (G.groverAvoidProj B).comp
        (G.groverStep.toLinearIsometry.toContinuousLinearMap.comp (G.groverSurvive B m)) := by
  rfl

/-- First-exit wave operator at stopping time $\tau_B = t \ge 1$ into the vertex set `B`. -/
noncomputable def groverExitWave (B : Set V) : ℕ → G.GroverHilbert →L[ℂ] G.GroverHilbert
  | 0 => 0
  | m + 1 => (G.groverHitProj B).comp
      (G.groverStep.toLinearIsometry.toContinuousLinearMap.comp (G.groverSurvive B m))

@[simp, grind =]
theorem groverExitWave_zero (B : Set V) : G.groverExitWave B 0 = 0 := by
  rfl

@[simp, grind =]
theorem groverExitWave_succ (B : Set V) (m : ℕ) :
    G.groverExitWave B (m + 1) =
      (G.groverHitProj B).comp
        (G.groverStep.toLinearIsometry.toContinuousLinearMap.comp (G.groverSurvive B m)) := by
  rfl

/-- Exact telescoping norm-square conservation between exited waves up to step `N` and the
surviving wave at step `N`. -/
theorem sum_norm_sq_groverExitWave_add_survive (B : Set V) (N : ℕ) (ψ : G.GroverHilbert) :
    (∑ m ∈ Finset.range N, ‖G.groverExitWave B (m + 1) ψ‖ ^ 2) +
      ‖G.groverSurvive B N ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hpyth := G.norm_sq_groverHitProj_add_avoidProj B (G.groverStep (G.groverSurvive B N ψ))
    have hiso : ‖G.groverStep (G.groverSurvive B N ψ)‖ = ‖G.groverSurvive B N ψ‖ :=
      G.groverStep.norm_map _
    rw [groverExitWave_succ, groverSurvive_succ]
    dsimp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    rw [hpyth, hiso, ih]

/-- Summability over all time steps of the squared Hilbert norm of the first-exit waves. -/
theorem summable_norm_sq_groverExitWave (B : Set V) (ψ : G.GroverHilbert) :
    Summable (fun t : ℕ ↦ ‖G.groverExitWave B t ψ‖ ^ 2) := by
  refine summable_of_sum_range_le (c := ‖ψ‖ ^ 2) (fun _ ↦ sq_nonneg _) (fun N ↦ ?_)
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ']
    simp only [groverExitWave_zero, zero_apply, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    linarith [G.sum_norm_sq_groverExitWave_add_survive B N ψ,
      sq_nonneg ‖G.groverSurvive B N ψ‖]

/-- Total probability mass of all first-exit waves into `B` is at most `‖ψ‖ ^ 2`. -/
theorem tsum_norm_sq_groverExitWave_le (B : Set V) (ψ : G.GroverHilbert) :
    (∑' t : ℕ, ‖G.groverExitWave B t ψ‖ ^ 2) ≤ ‖ψ‖ ^ 2 := by
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ sq_nonneg _) (fun N ↦ ?_)
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ']
    simp only [groverExitWave_zero, zero_apply, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    linarith [G.sum_norm_sq_groverExitWave_add_survive B N ψ,
      sq_nonneg ‖G.groverSurvive B N ψ‖]

/-- Coordinatewise summability of squared first-exit amplitudes at any dart `d`. -/
theorem summable_norm_sq_groverExitWave_apply (B : Set V) (ψ : G.GroverHilbert) (d : G.Dart) :
    Summable (fun t : ℕ ↦ ‖G.groverExitWave B t ψ d‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun t ↦ ?_)
    (G.summable_norm_sq_groverExitWave B ψ)
  have hle : ‖G.groverExitWave B t ψ d‖ ≤ ‖G.groverExitWave B t ψ‖ :=
    lp.norm_apply_le_norm (by norm_num) (G.groverExitWave B t ψ) d
  gcongr

/-- Total first-exit probability into `B` along dart `d₁` starting from dart `d₀`. -/
noncomputable def groverExitProb (B : Set V) (d₀ d₁ : G.Dart) : ℝ := by
  classical
  exact ∑' t : ℕ, ‖G.groverExitWave B t (lp.single 2 d₀ 1) d₁‖ ^ 2

theorem groverExitProb_def [DecidableEq G.Dart] (B : Set V) (d₀ d₁ : G.Dart) :
    G.groverExitProb B d₀ d₁ =
      ∑' t : ℕ, ‖G.groverExitWave B t (lp.single 2 d₀ 1) d₁‖ ^ 2 := by
  unfold groverExitProb
  refine tsum_congr fun t ↦
    congrArg (fun ψ : G.GroverHilbert ↦ ‖G.groverExitWave B t ψ d₁‖ ^ 2) ?_
  congr 1
  exact Subsingleton.elim _ _

/-- Total first-exit probability into `B` hitting vertex `y` starting from dart `d₀`. -/
noncomputable def groverVertexExitProb (B : Set V) (d₀ : G.Dart) (y : V) : ℝ :=
  ∑ w : G.neighborSet y, G.groverExitProb B d₀ (G.dartOfNeighborSet y w)

theorem groverVertexExitProb_def (B : Set V) (d₀ : G.Dart) (y : V) :
    G.groverVertexExitProb B d₀ y =
      ∑ w : G.neighborSet y, G.groverExitProb B d₀ (G.dartOfNeighborSet y w) := by
  rfl

end StoppingEvolution

end FirstExit

/-! ### Graph Isomorphism Invariance -/

namespace Iso

section Invariance

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private def isoDartEquiv (e : G ≃g H) : G.Dart ≃ H.Dart where
  toFun := e.toHom.mapDart
  invFun := e.symm.toHom.mapDart
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp

/-- Unitary pushforward of `GroverHilbert` states along a graph isomorphism `e : G ≃g H`. -/
noncomputable def mapGroverHilbert (e : G ≃g H) : G.GroverHilbert ≃ₗᵢ[ℂ] H.GroverHilbert :=
  lpCongr (isoDartEquiv e)

@[simp, grind =]
theorem mapGroverHilbert_apply_symm (e : G ≃g H) (ψ : G.GroverHilbert) (d' : H.Dart) :
    e.mapGroverHilbert ψ d' = ψ (e.symm.toHom.mapDart d') := by
  rfl

@[grind =]
theorem mapGroverHilbert_apply (e : G ≃g H) (ψ : G.GroverHilbert) (d : G.Dart) :
    e.mapGroverHilbert ψ (e.toHom.mapDart d) = ψ d :=
  congrArg ψ ((isoDartEquiv e).left_inv d)

@[simp, grind =]
theorem mapGroverHilbert_symm (e : G ≃g H) :
    e.mapGroverHilbert.symm = e.symm.mapGroverHilbert := by
  ext ψ d
  rfl

theorem mapGroverHilbert_single [DecidableEq G.Dart] [DecidableEq H.Dart]
    (e : G ≃g H) (d₀ : G.Dart) (c : ℂ) :
    e.mapGroverHilbert (lp.single 2 d₀ c) = lp.single 2 (e.toHom.mapDart d₀) c := by
  ext d'
  obtain ⟨d, rfl⟩ := (isoDartEquiv e).surjective d'
  change e.mapGroverHilbert (lp.single 2 d₀ c) (e.toHom.mapDart d) =
    (lp.single 2 (e.toHom.mapDart d₀) c : H.GroverHilbert) (e.toHom.mapDart d)
  rw [mapGroverHilbert_apply]
  by_cases hd : d = d₀
  · subst hd
    rw [lp_single_apply_self, lp_single_apply_self]
  · have hd' : e.toHom.mapDart d ≠ e.toHom.mapDart d₀ :=
      fun h ↦ hd ((isoDartEquiv e).injective h)
    rw [lp_single_apply_ne d₀ c hd, lp_single_apply_ne (e.toHom.mapDart d₀) c hd']

/-- A graph isomorphism intertwines `groverShift`. -/
theorem mapGroverHilbert_groverShift (e : G ≃g H) (ψ : G.GroverHilbert) :
    H.groverShift (e.mapGroverHilbert ψ) = e.mapGroverHilbert (G.groverShift ψ) := by
  ext d'
  rw [groverShift_apply, mapGroverHilbert_apply_symm, mapGroverHilbert_apply_symm,
    groverShift_apply]
  rfl

private lemma dartOfNeighborSet_mapNeighborSet (e : G ≃g H) (v : V) (w : G.neighborSet v) :
    H.dartOfNeighborSet (e v) (e.mapNeighborSet v w) =
      e.toHom.mapDart (G.dartOfNeighborSet v w) := by
  ext <;> rfl

private lemma mapGroverHilbert_groverHitProj (e : G ≃g H) (B : Set V) (ψ : G.GroverHilbert) :
    H.groverHitProj (e '' B) (e.mapGroverHilbert ψ) =
      e.mapGroverHilbert (G.groverHitProj B ψ) := by
  classical
  ext d'
  obtain ⟨d, rfl⟩ := (isoDartEquiv e).surjective d'
  change H.groverHitProj (e '' B) (e.mapGroverHilbert ψ) (e.toHom.mapDart d) =
    e.mapGroverHilbert (G.groverHitProj B ψ) (e.toHom.mapDart d)
  have hmem : (e.toHom.mapDart d).fst ∈ e '' B ↔ d.fst ∈ B := e.injective.mem_set_image
  rw [mapGroverHilbert_apply, groverHitProj_apply, groverHitProj_apply, hmem]
  split_ifs
  · exact e.mapGroverHilbert_apply ψ d
  · rfl

private lemma mapGroverHilbert_groverAvoidProj (e : G ≃g H) (B : Set V) (ψ : G.GroverHilbert) :
    H.groverAvoidProj (e '' B) (e.mapGroverHilbert ψ) =
      e.mapGroverHilbert (G.groverAvoidProj B ψ) := by
  classical
  ext d'
  obtain ⟨d, rfl⟩ := (isoDartEquiv e).surjective d'
  change H.groverAvoidProj (e '' B) (e.mapGroverHilbert ψ) (e.toHom.mapDart d) =
    e.mapGroverHilbert (G.groverAvoidProj B ψ) (e.toHom.mapDart d)
  have hmem : (e.toHom.mapDart d).fst ∈ e '' B ↔ d.fst ∈ B := e.injective.mem_set_image
  rw [mapGroverHilbert_apply, groverAvoidProj_apply, groverAvoidProj_apply, hmem]
  split_ifs
  · rfl
  · exact e.mapGroverHilbert_apply ψ d

section LocallyFiniteIso

variable [LocallyFinite G] [LocallyFinite H]

private lemma degree_map_eq (e : G ≃g H) (v : V) : H.degree (e v) = G.degree v := by
  rw [← H.card_neighborSet_eq_degree, ← G.card_neighborSet_eq_degree]
  exact (Fintype.card_congr (e.mapNeighborSet v)).symm

/-- A graph isomorphism intertwines `groverCoin`. -/
theorem mapGroverHilbert_groverCoin (e : G ≃g H) (ψ : G.GroverHilbert) :
    H.groverCoin (e.mapGroverHilbert ψ) = e.mapGroverHilbert (G.groverCoin ψ) := by
  ext d'
  obtain ⟨d, rfl⟩ := (isoDartEquiv e).surjective d'
  change H.groverCoin (e.mapGroverHilbert ψ) (e.toHom.mapDart d) =
    e.mapGroverHilbert (G.groverCoin ψ) (e.toHom.mapDart d)
  rw [mapGroverHilbert_apply, groverCoin_apply, groverCoin_apply]
  have hfst : (e.toHom.mapDart d).fst = e d.fst := rfl
  rw [hfst, mapGroverHilbert_apply, degree_map_eq]
  congr 2
  rw [← (e.mapNeighborSet d.fst).sum_comp]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [dartOfNeighborSet_mapNeighborSet, mapGroverHilbert_apply]

/-- A graph isomorphism intertwines the single-step unitary `groverStep`. -/
theorem mapGroverHilbert_groverStep (e : G ≃g H) (ψ : G.GroverHilbert) :
    H.groverStep (e.mapGroverHilbert ψ) = e.mapGroverHilbert (G.groverStep ψ) := by
  rw [groverStep_apply, groverStep_apply, mapGroverHilbert_groverCoin,
    mapGroverHilbert_groverShift]

/-- A graph isomorphism intertwines all `m`-step survival waves `groverSurvive`. -/
theorem mapGroverHilbert_groverSurvive (e : G ≃g H) (B : Set V) (m : ℕ) (ψ : G.GroverHilbert) :
    H.groverSurvive (e '' B) m (e.mapGroverHilbert ψ) =
      e.mapGroverHilbert (G.groverSurvive B m ψ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [groverSurvive_succ, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    rw [ih, mapGroverHilbert_groverStep, mapGroverHilbert_groverAvoidProj]

/-- A graph isomorphism intertwines all first-exit waves `groverExitWave`. -/
theorem mapGroverHilbert_groverExitWave (e : G ≃g H) (B : Set V) (t : ℕ) (ψ : G.GroverHilbert) :
    H.groverExitWave (e '' B) t (e.mapGroverHilbert ψ) =
      e.mapGroverHilbert (G.groverExitWave B t ψ) := by
  cases t with
  | zero => simp
  | succ m =>
    simp only [groverExitWave_succ, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
    rw [mapGroverHilbert_groverSurvive, mapGroverHilbert_groverStep,
      mapGroverHilbert_groverHitProj]

/-- Dart-to-dart first-exit probabilities are invariant under graph isomorphisms. -/
theorem groverExitProb_eq (e : G ≃g H) (B : Set V) (d₀ d₁ : G.Dart) :
    H.groverExitProb (e '' B) (e.toHom.mapDart d₀) (e.toHom.mapDart d₁) =
      G.groverExitProb B d₀ d₁ := by
  classical
  rw [groverExitProb_def, groverExitProb_def]
  refine tsum_congr fun t ↦ ?_
  rw [← e.mapGroverHilbert_single d₀ 1, e.mapGroverHilbert_groverExitWave,
    e.mapGroverHilbert_apply]

/-- Vertex first-exit probabilities are invariant under graph isomorphisms. -/
theorem groverVertexExitProb_eq (e : G ≃g H) (B : Set V) (d₀ : G.Dart) (y : V) :
    H.groverVertexExitProb (e '' B) (e.toHom.mapDart d₀) (e y) =
      G.groverVertexExitProb B d₀ y := by
  rw [groverVertexExitProb_def, groverVertexExitProb_def, ← (e.mapNeighborSet y).sum_comp]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [dartOfNeighborSet_mapNeighborSet, e.groverExitProb_eq]

end LocallyFiniteIso

end Invariance

end Iso

/-! ### Section 3: Standard Double Sierpinski Gasket and Recurrence Conjecture -/

section DoubleSierpinski

/-- Level-`n` vertex set of the standard unit-basis Sierpinski gasket simplex in `ℤ × ℤ`. -/
def sierpinskiSimplexVerts : ℕ → Finset (ℤ × ℤ)
  | 0 => {(0, 0), (1, 0), (0, 1)}
  | n + 1 =>
      let S := sierpinskiSimplexVerts n
      S ∪ S.image (fun p ↦ p + ((2 : ℤ) ^ n, 0)) ∪ S.image (fun p ↦ p + (0, (2 : ℤ) ^ n))

/-- Level-`n` undirected edge set of the standard unit-basis Sierpinski gasket simplex. -/
def sierpinskiSimplexEdges : ℕ → Finset (Sym2 (ℤ × ℤ))
  | 0 => {s((0, 0), (1, 0)), s((0, 0), (0, 1)), s((1, 0), (0, 1))}
  | n + 1 =>
      let E := sierpinskiSimplexEdges n
      E ∪ E.image (Sym2.map (fun p ↦ p + ((2 : ℤ) ^ n, 0))) ∪
        E.image (Sym2.map (fun p ↦ p + (0, (2 : ℤ) ^ n)))

/-- Vertex set of the infinite double Sierpinski gasket in `ℤ × ℤ`. -/
def doubleSierpinskiVerts : Set (ℤ × ℤ) :=
  ⋃ n : ℕ, ((sierpinskiSimplexVerts n ∪
    (sierpinskiSimplexVerts n).image (-·) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))

private def sierpinskiUnitSteps : Finset (ℤ × ℤ) :=
  {(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)}

private lemma neg_mem_sierpinskiUnitSteps {d : ℤ × ℤ} (hd : d ∈ sierpinskiUnitSteps) :
    -d ∈ sierpinskiUnitSteps := by
  fin_cases hd <;> decide

private lemma sub_mem_unitSteps_and_nonneg_of_mem_simplexEdges :
    ∀ {n : ℕ} {x y : ℤ × ℤ}, s(x, y) ∈ sierpinskiSimplexEdges n →
      y - x ∈ sierpinskiUnitSteps ∧ 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ 0 ≤ y.1 ∧ 0 ≤ y.2
  | 0, x, y, h => by
    simp only [sierpinskiSimplexEdges, Finset.mem_insert, Finset.mem_singleton,
      Sym2.eq_iff] at h
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  | n + 1, x, y, h => by
    simp only [sierpinskiSimplexEdges, Finset.mem_union, Finset.mem_image] at h
    have hpow : (0 : ℤ) ≤ (2 : ℤ) ^ n := by positivity
    rcases h with (h | ⟨e, he, heq⟩) | ⟨e, he, heq⟩
    · exact sub_mem_unitSteps_and_nonneg_of_mem_simplexEdges h
    · induction e using Sym2.ind with
      | _ a b =>
        change s(a + ((2 : ℤ) ^ n, 0), b + ((2 : ℤ) ^ n, 0)) = s(x, y) at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨hd, ha1, ha2, hb1, hb2⟩ :=
            sub_mem_unitSteps_and_nonneg_of_mem_simplexEdges he
          refine ⟨?_, add_nonneg ha1 hpow, by simpa using ha2,
            add_nonneg hb1 hpow, by simpa using hb2⟩
          rwa [add_sub_add_right_eq_sub]
        · rw [Sym2.eq_swap] at he
          obtain ⟨hd, hb1, hb2, ha1, ha2⟩ :=
            sub_mem_unitSteps_and_nonneg_of_mem_simplexEdges he
          refine ⟨?_, add_nonneg hb1 hpow, by simpa using hb2,
            add_nonneg ha1 hpow, by simpa using ha2⟩
          rwa [add_sub_add_right_eq_sub]
    · induction e using Sym2.ind with
      | _ a b =>
        change s(a + (0, (2 : ℤ) ^ n), b + (0, (2 : ℤ) ^ n)) = s(x, y) at heq
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨hd, ha1, ha2, hb1, hb2⟩ :=
            sub_mem_unitSteps_and_nonneg_of_mem_simplexEdges he
          refine ⟨?_, by simpa using ha1, add_nonneg ha2 hpow,
            by simpa using hb1, add_nonneg hb2 hpow⟩
          rwa [add_sub_add_right_eq_sub]
        · rw [Sym2.eq_swap] at he
          obtain ⟨hd, hb1, hb2, ha1, ha2⟩ :=
            sub_mem_unitSteps_and_nonneg_of_mem_simplexEdges he
          refine ⟨?_, by simpa using hb1, add_nonneg hb2 hpow,
            by simpa using ha1, add_nonneg ha2 hpow⟩
          rwa [add_sub_add_right_eq_sub]

private lemma edge_double_props {n : ℕ} {x y : ℤ × ℤ}
    (h : s(x, y) ∈ sierpinskiSimplexEdges n ∪
      (sierpinskiSimplexEdges n).image (Sym2.map (-·))) :
    y - x ∈ sierpinskiUnitSteps ∧
      ((0 ≤ x.1 ∧ 0 ≤ x.2 ∧ 0 ≤ y.1 ∧ 0 ≤ y.2) ∨
        (x.1 ≤ 0 ∧ x.2 ≤ 0 ∧ y.1 ≤ 0 ∧ y.2 ≤ 0)) := by
  simp only [Finset.mem_union, Finset.mem_image] at h
  rcases h with h | ⟨e, he, heq⟩
  · obtain ⟨hd, hq⟩ := sub_mem_unitSteps_and_nonneg_of_mem_simplexEdges h
    exact ⟨hd, Or.inl hq⟩
  · induction e using Sym2.ind with
    | _ a b =>
      change s(-a, -b) = s(x, y) at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain ⟨hd, ha1, ha2, hb1, hb2⟩ := sub_mem_unitSteps_and_nonneg_of_mem_simplexEdges he
        refine ⟨?_, Or.inr ⟨by simpa using ha1, by simpa using ha2,
          by simpa using hb1, by simpa using hb2⟩⟩
        have hneg : -(b - a) ∈ sierpinskiUnitSteps := neg_mem_sierpinskiUnitSteps hd
        convert hneg using 1
        abel
      · rw [Sym2.eq_swap] at he
        obtain ⟨hd, hb1, hb2, ha1, ha2⟩ := sub_mem_unitSteps_and_nonneg_of_mem_simplexEdges he
        refine ⟨?_, Or.inr ⟨by simpa using hb1, by simpa using hb2,
          by simpa using ha1, by simpa using ha2⟩⟩
        have hneg : -(a - b) ∈ sierpinskiUnitSteps := neg_mem_sierpinskiUnitSteps hd
        convert hneg using 1
        abel

/-- The infinite double Sierpinski gasket graph on `doubleSierpinskiVerts`. -/
def doubleSierpinskiGraph : SimpleGraph doubleSierpinskiVerts where
  Adj u v := ∃ n : ℕ, s(u.1, v.1) ∈ sierpinskiSimplexEdges n ∪
    (sierpinskiSimplexEdges n).image (Sym2.map (-·))
  symm := ⟨fun _ _ ⟨n, hn⟩ ↦ ⟨n, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun u ⟨_, hn⟩ ↦ by
    have hd := (edge_double_props hn).1
    rw [sub_self] at hd
    revert hd; decide⟩

/-- Every vertex of `doubleSierpinskiGraph` has a finite neighbor set. -/
theorem finite_neighborSet_doubleSierpinskiGraph (u : doubleSierpinskiVerts) :
    (doubleSierpinskiGraph.neighborSet u).Finite := by
  let S : Finset (ℤ × ℤ) := Finset.image (fun d ↦ u.1 + d) sierpinskiUnitSteps
  have hfin : (Subtype.val ⁻¹' (S : Set (ℤ × ℤ)) : Set doubleSierpinskiVerts).Finite :=
    (Finset.finite_toSet S).preimage Subtype.val_injective.injOn
  refine hfin.subset fun v hv ↦ ?_
  have hadj : doubleSierpinskiGraph.Adj u v := hv
  rcases hadj with ⟨_, hn⟩
  simp only [Set.mem_preimage, Finset.coe_image, Set.mem_image, Finset.mem_coe, S]
  exact ⟨v.1 - u.1, (edge_double_props hn).1, add_sub_cancel _ _⟩

/-- Every vertex of `doubleSierpinskiGraph` has finitely many neighbors (bounded by the six
nearest-neighbor lattice steps). -/
noncomputable instance instLocallyFiniteDoubleSierpinskiGraph :
    LocallyFinite doubleSierpinskiGraph :=
  fun u ↦ (finite_neighborSet_doubleSierpinskiGraph u).fintype

private lemma mem_doubleSierpinskiVerts_of_mem_zero {p : ℤ × ℤ}
    (hp : p ∈ sierpinskiSimplexVerts 0 ∪ (sierpinskiSimplexVerts 0).image (-·)) :
    p ∈ doubleSierpinskiVerts :=
  Set.mem_iUnion.mpr ⟨0, hp⟩

/-- The origin vertex `(0, 0)` of `doubleSierpinskiGraph`. -/
def doubleSierpinskiOrigin : doubleSierpinskiVerts :=
  ⟨(0, 0), mem_doubleSierpinskiVerts_of_mem_zero (by decide)⟩

/-- The unit horizontal neighbor `(1, 0)` of the origin in `doubleSierpinskiGraph`. -/
def doubleSierpinskiStepZero : doubleSierpinskiVerts :=
  ⟨(1, 0), mem_doubleSierpinskiVerts_of_mem_zero (by decide)⟩

/-- The canonical initial dart `(0, 0) → (1, 0)` of `doubleSierpinskiGraph`. -/
def doubleSierpinskiOriginDart : doubleSierpinskiGraph.Dart :=
  ⟨(doubleSierpinskiOrigin, doubleSierpinskiStepZero), ⟨0, by decide⟩⟩

/-- The level-`n` stopping vertex set `{(0, 0), (±2^n, 0), (0, ±2^n)}` of
`doubleSierpinskiGraph`. -/
def doubleSierpinskiBoundary (n : ℕ) : Set doubleSierpinskiVerts :=
  {u | u.1 ∈ ({(0, 0), ((2 : ℤ) ^ n, 0), (0, (2 : ℤ) ^ n),
    (-((2 : ℤ) ^ n), 0), (0, -((2 : ℤ) ^ n))} : Finset (ℤ × ℤ))}

theorem sierpinskiSimplexVerts_zero :
    sierpinskiSimplexVerts 0 = {(0, 0), (1, 0), (0, 1)} := by rfl

theorem sierpinskiSimplexVerts_succ (n : ℕ) :
    sierpinskiSimplexVerts (n + 1) =
      let S := sierpinskiSimplexVerts n
      S ∪ S.image (fun p ↦ p + ((2 : ℤ) ^ n, 0)) ∪ S.image (fun p ↦ p + (0, (2 : ℤ) ^ n)) := by
  rfl

theorem sierpinskiSimplexEdges_zero :
    sierpinskiSimplexEdges 0 =
      {s((0, 0), (1, 0)), s((0, 0), (0, 1)), s((1, 0), (0, 1))} := by rfl

theorem sierpinskiSimplexEdges_succ (n : ℕ) :
    sierpinskiSimplexEdges (n + 1) =
      let E := sierpinskiSimplexEdges n
      E ∪ E.image (Sym2.map (fun p ↦ p + ((2 : ℤ) ^ n, 0))) ∪
        E.image (Sym2.map (fun p ↦ p + (0, (2 : ℤ) ^ n))) := by
  rfl

theorem mem_doubleSierpinskiVerts_iff {p : ℤ × ℤ} :
    p ∈ doubleSierpinskiVerts ↔
      ∃ n : ℕ, p ∈ sierpinskiSimplexVerts n ∪ (sierpinskiSimplexVerts n).image (-·) := by
  rw [doubleSierpinskiVerts, Set.mem_iUnion]
  rfl

theorem doubleSierpinskiGraph_adj (u v : doubleSierpinskiVerts) :
    doubleSierpinskiGraph.Adj u v ↔
      ∃ n : ℕ, s(u.1, v.1) ∈ sierpinskiSimplexEdges n ∪
        (sierpinskiSimplexEdges n).image (Sym2.map (-·)) := by
  exact Iff.rfl

@[simp] theorem doubleSierpinskiOrigin_val : doubleSierpinskiOrigin.1 = (0, 0) := by rfl

@[simp] theorem doubleSierpinskiStepZero_val : doubleSierpinskiStepZero.1 = (1, 0) := by rfl

@[simp] theorem doubleSierpinskiOriginDart_fst :
    doubleSierpinskiOriginDart.fst = doubleSierpinskiOrigin := by rfl

@[simp] theorem doubleSierpinskiOriginDart_snd :
    doubleSierpinskiOriginDart.snd = doubleSierpinskiStepZero := by rfl

theorem mem_doubleSierpinskiBoundary_iff (n : ℕ) (u : doubleSierpinskiVerts) :
    u ∈ doubleSierpinskiBoundary n ↔
      u.1 ∈ ({(0, 0), ((2 : ℤ) ^ n, 0), (0, (2 : ℤ) ^ n),
        (-((2 : ℤ) ^ n), 0), (0, -((2 : ℤ) ^ n))} : Finset (ℤ × ℤ)) := by
  exact Iff.rfl

/-- Canonical open conjecture asserting that the coined Grover quantum walk on the infinite double
Sierpinski gasket returns to the origin across the level-`n` corner bottleneck with probability
tending to `1` as `n → ∞` (see K. Zhao and W.-S. Yang, *J. Math. Phys.* 63 (2022), 042201). -/
def GroverSierpinskiRecurrenceConjecture : Prop :=
  Filter.Tendsto
    (fun n : ℕ ↦ doubleSierpinskiGraph.groverVertexExitProb
      (doubleSierpinskiBoundary n) doubleSierpinskiOriginDart doubleSierpinskiOrigin)
    Filter.atTop (nhds 1)

theorem groverSierpinskiRecurrenceConjecture_def :
    GroverSierpinskiRecurrenceConjecture =
      Filter.Tendsto
        (fun n : ℕ ↦ doubleSierpinskiGraph.groverVertexExitProb
          (doubleSierpinskiBoundary n) doubleSierpinskiOriginDart doubleSierpinskiOrigin)
        Filter.atTop (nhds 1) := by
  rfl

theorem groverSierpinskiRecurrenceConjecture_iff :
    GroverSierpinskiRecurrenceConjecture ↔
      Filter.Tendsto
        (fun n : ℕ ↦ doubleSierpinskiGraph.groverVertexExitProb
          (doubleSierpinskiBoundary n) doubleSierpinskiOriginDart doubleSierpinskiOrigin)
        Filter.atTop (nhds 1) := by
  rfl

private lemma adj_doubleSierpinskiOrigin_iff (v : doubleSierpinskiVerts) :
    doubleSierpinskiGraph.Adj doubleSierpinskiOrigin v ↔
      v.1 ∈ ({(1, 0), (0, 1), (-1, 0), (0, -1)} : Finset (ℤ × ℤ)) := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨hd, hq⟩ := edge_double_props hn
    have hd' : v.1 ∈ sierpinskiUnitSteps := by
      have heq : v.1 - (0, 0) = v.1 := sub_zero v.1
      rwa [← heq]
    simp only [sierpinskiUnitSteps, Finset.mem_insert, Finset.mem_singleton] at hd'
    rcases hd' with h | h | h | h | h | h
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · exfalso
      rw [h] at hq
      change (0 ≤ (0 : ℤ) ∧ 0 ≤ (0 : ℤ) ∧ 0 ≤ (1 : ℤ) ∧ 0 ≤ (-1 : ℤ)) ∨
        ((0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0 ∧ (-1 : ℤ) ≤ 0) at hq
      omega
    · exfalso
      rw [h] at hq
      change (0 ≤ (0 : ℤ) ∧ 0 ≤ (0 : ℤ) ∧ 0 ≤ (-1 : ℤ) ∧ 0 ≤ (1 : ℤ)) ∨
        ((0 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 0 ∧ (-1 : ℤ) ≤ 0 ∧ (1 : ℤ) ≤ 0) at hq
      omega
  · intro hv
    refine ⟨0, ?_⟩
    change s((0, 0), v.1) ∈ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h | h | h <;> rw [h] <;> decide

/-- The origin vertex `(0, 0)` of `doubleSierpinskiGraph` has degree `4`, with nearest neighbors
`(1, 0)`, `(0, 1)`, `(-1, 0)`, and `(0, -1)`. -/
theorem doubleSierpinskiGraph_degree_origin :
    doubleSierpinskiGraph.degree doubleSierpinskiOrigin = 4 := by
  let v1 : doubleSierpinskiVerts := doubleSierpinskiStepZero
  let v2 : doubleSierpinskiVerts := ⟨(0, 1), mem_doubleSierpinskiVerts_of_mem_zero (by decide)⟩
  let v3 : doubleSierpinskiVerts := ⟨(-1, 0), mem_doubleSierpinskiVerts_of_mem_zero (by decide)⟩
  let v4 : doubleSierpinskiVerts := ⟨(0, -1), mem_doubleSierpinskiVerts_of_mem_zero (by decide)⟩
  have hset : doubleSierpinskiGraph.neighborFinset doubleSierpinskiOrigin = {v1, v2, v3, v4} := by
    ext v
    rw [mem_neighborFinset, adj_doubleSierpinskiOrigin_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, ← Subtype.val_inj]
    rfl
  rw [← card_neighborFinset_eq_degree, hset]
  decide

private lemma mem_boundary_zero_of_adj_origin {v : doubleSierpinskiVerts}
    (hv : doubleSierpinskiGraph.Adj doubleSierpinskiOrigin v) :
    v ∈ doubleSierpinskiBoundary 0 := by
  have hv' := (adj_doubleSierpinskiOrigin_iff v).mp hv
  change v.1 ∈ ({(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1)} : Finset (ℤ × ℤ))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv' ⊢
  tauto

private lemma mem_boundary_zero_origin :
    doubleSierpinskiOrigin ∈ doubleSierpinskiBoundary 0 := by
  change (0, 0) ∈ ({(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1)} : Finset (ℤ × ℤ))
  decide

private lemma mem_boundary_zero_stepZero :
    doubleSierpinskiStepZero ∈ doubleSierpinskiBoundary 0 := by
  change (1, 0) ∈ ({(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1)} : Finset (ℤ × ℤ))
  decide

private lemma groverStep_originDart_eq_zero_of_snd_ne
    {d : doubleSierpinskiGraph.Dart} (hd : d.snd ≠ doubleSierpinskiOrigin) :
    doubleSierpinskiGraph.groverStep (lp.single 2 doubleSierpinskiOriginDart 1) d = 0 := by
  rw [groverStep_single_apply]
  have hd' : d.snd ≠ doubleSierpinskiOriginDart.fst := hd
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hd'

private lemma groverSurvive_boundary_zero_succ :
    ∀ k : ℕ, doubleSierpinskiGraph.groverSurvive (doubleSierpinskiBoundary 0) (k + 1)
      (lp.single 2 doubleSierpinskiOriginDart 1) = 0
  | 0 => by
    classical
    ext d
    rw [groverSurvive_succ, groverSurvive_zero]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      groverAvoidProj_apply, lp.coeFn_zero, Pi.zero_apply]
    split_ifs with hd
    · rfl
    · refine groverStep_originDart_eq_zero_of_snd_ne (fun hsnd ↦ hd ?_)
      exact mem_boundary_zero_of_adj_origin (hsnd ▸ d.adj.symm)
  | k + 1 => by
    rw [groverSurvive_succ]
    simp only [ContinuousLinearMap.comp_apply, groverSurvive_boundary_zero_succ k, map_zero]

private lemma groverExitWave_boundary_zero_add_two (k : ℕ) :
    doubleSierpinskiGraph.groverExitWave (doubleSierpinskiBoundary 0) (k + 2)
      (lp.single 2 doubleSierpinskiOriginDart 1) = 0 := by
  rw [groverExitWave_succ]
  simp only [ContinuousLinearMap.comp_apply, groverSurvive_boundary_zero_succ k, map_zero]

/-- At level `0`, all four neighbors of `(0, 0)` belong to `doubleSierpinskiBoundary 0`, so the
Grover walk starting along `doubleSierpinskiOriginDart` exits completely at step `1` on those four
neighbors and has return probability `0` at `(0, 0)`. -/
theorem doubleSierpinskiGraph_groverVertexExitProb_zero_origin :
    doubleSierpinskiGraph.groverVertexExitProb (doubleSierpinskiBoundary 0)
      doubleSierpinskiOriginDart doubleSierpinskiOrigin = 0 := by
  rw [groverVertexExitProb_def]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  rw [groverExitProb_def]
  have hfun : ∀ t : ℕ, ‖doubleSierpinskiGraph.groverExitWave (doubleSierpinskiBoundary 0) t
      (lp.single 2 doubleSierpinskiOriginDart 1)
      (doubleSierpinskiGraph.dartOfNeighborSet doubleSierpinskiOrigin w)‖ ^ 2 = 0 := by
    intro t
    rcases t with _ | _ | k
    · simp
    · rw [groverExitWave_succ, groverSurvive_zero]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
      have hmem : (doubleSierpinskiGraph.dartOfNeighborSet doubleSierpinskiOrigin w).fst ∈
          doubleSierpinskiBoundary 0 := mem_boundary_zero_origin
      rw [doubleSierpinskiGraph.groverHitProj_apply_of_mem _ hmem,
        groverStep_originDart_eq_zero_of_snd_ne
          (doubleSierpinskiGraph.dartOfNeighborSet doubleSierpinskiOrigin w).snd_ne_fst]
      simp
    · rw [groverExitWave_boundary_zero_add_two k]
      simp
  simp_rw [hfun]
  exact tsum_zero

/-- At level `0`, the Grover walk starting along `doubleSierpinskiOriginDart` exits at the
neighbor `(1, 0)` with probability `1 / 4`. -/
theorem doubleSierpinskiGraph_groverVertexExitProb_zero_stepZero :
    doubleSierpinskiGraph.groverVertexExitProb (doubleSierpinskiBoundary 0)
      doubleSierpinskiOriginDart doubleSierpinskiStepZero = 1 / 4 := by
  rw [groverVertexExitProb_def]
  let w₀ : doubleSierpinskiGraph.neighborSet doubleSierpinskiStepZero :=
    ⟨doubleSierpinskiOrigin, doubleSierpinskiOriginDart.adj.symm⟩
  rw [Finset.sum_eq_single w₀]
  · rw [groverExitProb_def, tsum_eq_single 1]
    · rw [groverExitWave_succ, groverSurvive_zero]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
      have hd : doubleSierpinskiGraph.dartOfNeighborSet doubleSierpinskiStepZero w₀ =
          doubleSierpinskiOriginDart.symm := by ext <;> rfl
      have hmem : doubleSierpinskiOriginDart.symm.fst ∈ doubleSierpinskiBoundary 0 :=
        mem_boundary_zero_stepZero
      rw [hd, doubleSierpinskiGraph.groverHitProj_apply_of_mem _ hmem, groverStep_single_apply]
      have hsnd : doubleSierpinskiOriginDart.symm.snd = doubleSierpinskiOriginDart.fst := rfl
      have hsymm : doubleSierpinskiOriginDart.symm.symm = doubleSierpinskiOriginDart :=
        Dart.symm_symm _
      have hdeg : doubleSierpinskiGraph.degree doubleSierpinskiOriginDart.fst = 4 :=
        doubleSierpinskiGraph_degree_origin
      simp only [hsnd, ↓reduceIte, hsymm, hdeg]
      norm_num
    · intro t ht
      rcases t with _ | _ | k
      · simp
      · exact absurd rfl ht
      · rw [groverExitWave_boundary_zero_add_two k]
        simp
  · intro w _ hne
    rw [groverExitProb_def]
    have hfun : ∀ t : ℕ, ‖doubleSierpinskiGraph.groverExitWave (doubleSierpinskiBoundary 0) t
        (lp.single 2 doubleSierpinskiOriginDart 1)
        (doubleSierpinskiGraph.dartOfNeighborSet doubleSierpinskiStepZero w)‖ ^ 2 = 0 := by
      intro t
      rcases t with _ | _ | k
      · simp
      · rw [groverExitWave_succ, groverSurvive_zero]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
        have hmem : (doubleSierpinskiGraph.dartOfNeighborSet doubleSierpinskiStepZero w).fst ∈
            doubleSierpinskiBoundary 0 := mem_boundary_zero_stepZero
        have hsnd : (doubleSierpinskiGraph.dartOfNeighborSet doubleSierpinskiStepZero w).snd ≠
            doubleSierpinskiOrigin := fun h ↦ hne (Subtype.ext h)
        rw [doubleSierpinskiGraph.groverHitProj_apply_of_mem _ hmem,
          groverStep_originDart_eq_zero_of_snd_ne hsnd]
        simp
      · rw [groverExitWave_boundary_zero_add_two k]
        simp
    simp_rw [hfun]
    exact tsum_zero
  · intro habs; exact absurd (Finset.mem_univ w₀) habs

end DoubleSierpinski

end SimpleGraph
