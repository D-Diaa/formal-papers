module

public import PaperLib.InformationTheory.Coding.SkewCode.TimeVarying
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Controller Canonical Trellises, Active Burst Distance, Blocking, and Skew Trellis Codes

This module develops controller canonical trellises, distance-growth metrics, $\tau$-blocking into
fixed convolutional codes, and right-module skew trellis codes:

* For a skew polynomial generator matrix $G(D) \in F[D; \theta]^{k \times n}$ with row degrees
  $\nu_i = \max_j \deg(G_{ij})$ and external degree $\nu = \sum_{i = 1}^k \nu_i$, the controller
  canonical encoder has state space $\mathcal{S} = \prod_{i = 1}^k F^{\nu_i}$ (of cardinality
  $Q^\nu$ when $|F| = Q$) and reproduces `skewConvEncode G u t` at every step.
* Trellis paths starting and ending at state $0$ without zero-weight $0 \to 0$ edges define
  $\ell$-loops, the $\ell$-th order active burst distance $d_\ell^{\mathrm{b}} \in
  \mathbb{N}_\infty$, and the asymptotic slope $\sigma = \lim_{\ell \to \infty} d_\ell^{\mathrm{b}}
  / \ell$, bounding the free distance from above ($d_f \le d_\ell^{\mathrm{b}}$) when $G_0$ has
  full row rank.
* Any $\tau$-periodic skew polynomial matrix $G(D)$ ($\tau \ge 1$) blocks into an ordinary fixed
  convolutional generator matrix $\widehat{G}(D) \in F[D]^{(\tau k) \times (\tau n)}$ whose
  time-domain convolution matches the $\tau$-blocked skew convolution output.
* Right $\mathcal{Q}$-submodules of $\mathcal{Q}^n$ define skew trellis codes, whose right-module
  encoding rule $v^T(D) = G^T(D) u^T(D)$ acts causally via
  $$v_t = \sum_{i = 0}^{\min(t, \mu)} \theta^i(u_{t - i}) \, G_i,$$
  which is additive and linear over the fixed subfield $F^\theta$ (in particular $\mathbb{F}_q$ when
  $F = \mathbb{F}_{q^m}$ and $\theta(a) = a^q$) but fails $F$-linearity whenever $\theta^{i_0} \neq
  \mathrm{id}_F$ and $G_{i_0} \neq 0$ for some $i_0 \ge 1$.

## Main definitions

* `PaperLib.SkewConvCode.ControllerState`, `PaperLib.SkewConvCode.controllerNextState`,
  `PaperLib.SkewConvCode.controllerBranchLabel`, `PaperLib.SkewConvCode.controllerRunState`:
  controller canonical state space and transitions.
* `PaperLib.SkewConvCode.blockHammingWeight`, `PaperLib.SkewConvCode.TrellisPath`,
  `PaperLib.SkewConvCode.TrellisPath.IsLoop`, `PaperLib.SkewConvCode.activeBurstDistance`,
  `PaperLib.SkewConvCode.HasAsymptoticSlope`: block weight, $\ell$-loops, active burst distance
  $d_\ell^{\mathrm{b}}$, and asymptotic slope $\sigma$.
* `PaperLib.SkewConvCode.blockedPolyMatrix`, `PaperLib.SkewConvCode.blockedSkewPolyMatrix`,
  `PaperLib.SkewConvCode.blockedSeq`, `PaperLib.SkewConvCode.polyConvEncode`: $\tau$-blocking into
  ordinary fixed polynomial convolutional matrices.
* `PaperLib.SkewTrellisCode.skewTrellisEncode`: causal time-domain right-module skew trellis
  encoder.

## Main results

* `PaperLib.SkewConvCode.card_controllerState`,
  `PaperLib.SkewConvCode.controllerBranchLabel_controllerRunState`,
  `PaperLib.SkewConvCode.freeDistance_le_activeBurstDistance`: state-space cardinality, exact
  controller canonical state-transition realization, and $d_f \le d_\ell^{\mathrm{b}}$.
* `PaperLib.SkewConvCode.polyConvEncode_blockedPolyMatrix`: general $\tau$-blocking theorem into
  $[\tau n, \tau k]$ fixed convolutional codes.
* `PaperLib.SkewTrellisCode.seqCoeff_mulVec_transpose_ofPolyMatrix`,
  `PaperLib.SkewTrellisCode.skewTrellisEncode_smul_of_fix`,
  `PaperLib.SkewTrellisCode.exists_not_linear_skewTrellisEncode`: causal right-module encoding,
  fixed subfield $F^\theta$-linearity, and $F$-nonlinearity.

## References

* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes* (2003), Cambridge
  University Press, ISBN 978-0-521-78280-7.
* V. Sidorenko, W. Li, O. Günlü, and G. Kramer, *On Skew Convolutional and Trellis Codes* (2021),
  IEEE Information Theory Workshop (ITW), doi:10.1109/itw46852.2021.9457682.
-/

public section

namespace PaperLib.SkewConvCode

/-! ### Controller canonical state space, trellis loops, and active burst distance -/

section ControllerTrellis

/-- Controller canonical shift-register state space $\mathcal{S} = \prod_{i = 1}^k F^{\nu_i}$
associated to row degrees $\nu : \mathrm{Fin}\, k \to \mathbb{N}$. -/
@[expose] def ControllerState (F : Type*) {k : ℕ} (ν : Fin k → ℕ) : Type _ :=
  (i : Fin k) → Fin (ν i) → F

/-- Extensionality lemma for `PaperLib.SkewConvCode.ControllerState`. -/
@[ext]
theorem controllerState_ext {F : Type*} {k : ℕ} {ν : Fin k → ℕ}
    {s₁ s₂ : ControllerState F ν} (h : ∀ i j, s₁ i j = s₂ i j) : s₁ = s₂ :=
  funext fun i ↦ funext (h i)

instance instZeroControllerState {F : Type*} [Zero F] {k : ℕ} (ν : Fin k → ℕ) :
    Zero (ControllerState F ν) :=
  ⟨fun _ _ ↦ 0⟩

@[simp]
theorem controllerState_zero_apply {F : Type*} [Zero F] {k : ℕ} (ν : Fin k → ℕ)
    (i : Fin k) (j : Fin (ν i)) :
    (0 : ControllerState F ν) i j = 0 :=
  rfl

noncomputable instance instFintypeControllerState {F : Type*} [Fintype F] {k : ℕ}
    (ν : Fin k → ℕ) :
    Fintype (ControllerState F ν) := by
  classical
  exact Pi.instFintype

/-- When $|F| = Q$, the controller canonical state space $\prod_{i = 1}^k F^{\nu_i}$ has
cardinality $Q^{\sum_{i = 1}^k \nu_i}$. -/
theorem card_controllerState {F : Type*} [Fintype F] {k : ℕ} (ν : Fin k → ℕ) :
    Fintype.card (ControllerState F ν) = (Fintype.card F) ^ (∑ i : Fin k, ν i) := by
  classical
  let e : ControllerState F ν ≃ ((i : Fin k) → Fin (ν i) → F) := Equiv.refl _
  rw [Fintype.card_congr e, Fintype.card_pi]
  simp_rw [Fintype.card_fun, Fintype.card_fin]
  exact Finset.prod_pow_eq_pow_sum Finset.univ ν (Fintype.card F)

/-- Controller canonical register transition: given previous state $s \in \mathcal{S}$ and
current input block $u \in F^k$, shifts $u_i$ into the first stage of register $i$ and advances
existing stages by one unit. -/
@[expose] def controllerNextState {F : Type*} {k : ℕ} (ν : Fin k → ℕ) (s : ControllerState F ν)
    (u : Fin k → F) : ControllerState F ν :=
  fun i j ↦ if _hj : j.1 = 0 then u i else s i ⟨j.1 - 1, by omega⟩

/-- Definitional unfolding of `PaperLib.SkewConvCode.controllerNextState`. -/
theorem controllerNextState_def {F : Type*} {k : ℕ} (ν : Fin k → ℕ)
    (s : ControllerState F ν) (u : Fin k → F) :
    controllerNextState ν s u =
      fun i j ↦ if _hj : j.1 = 0 then u i else s i ⟨j.1 - 1, by omega⟩ :=
  rfl

@[simp, grind =]
theorem controllerNextState_apply {F : Type*} {k : ℕ} (ν : Fin k → ℕ)
    (s : ControllerState F ν) (u : Fin k → F) (i : Fin k) (j : Fin (ν i)) :
    controllerNextState ν s u i j =
      if _hj : j.1 = 0 then u i else s i ⟨j.1 - 1, by omega⟩ :=
  rfl

@[simp]
theorem controllerNextState_zero {F : Type*} [Zero F] {k : ℕ} (ν : Fin k → ℕ) :
    controllerNextState ν (0 : ControllerState F ν) 0 = 0 := by
  ext i j
  simp only [controllerNextState_apply, Pi.zero_apply, controllerState_zero_apply]
  split_ifs <;> rfl

/-- Branch output label $v_t \in F^n$ emitted at time $t$ from controller canonical state
$s \in \mathcal{S}$ and input block $u \in F^k$. -/
@[expose] noncomputable def controllerBranchLabel {F : Type*} [Ring F] {θ : F ≃+* F} {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (t : ℕ)
    (s : ControllerState F (rowDegree G)) (u : Fin k → F) : Fin n → F :=
  fun c ↦ ∑ i : Fin k, (u i * (θ ^ t) ((G i c).coeff 0) +
    ∑ j : Fin (rowDegree G i),
      if j.1 + 1 ≤ t then s i j * (θ ^ (t - (j.1 + 1))) ((G i c).coeff (j.1 + 1)) else 0)

/-- Definitional unfolding of `PaperLib.SkewConvCode.controllerBranchLabel`. -/
theorem controllerBranchLabel_def {F : Type*} [Ring F] {θ : F ≃+* F} {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (t : ℕ)
    (s : ControllerState F (rowDegree G)) (u : Fin k → F) :
    controllerBranchLabel G t s u =
      fun c ↦ ∑ i : Fin k, (u i * (θ ^ t) ((G i c).coeff 0) +
        ∑ j : Fin (rowDegree G i),
          if j.1 + 1 ≤ t then s i j * (θ ^ (t - (j.1 + 1))) ((G i c).coeff (j.1 + 1)) else 0) :=
  rfl

@[simp]
theorem controllerBranchLabel_zero {F : Type*} [Ring F] {θ : F ≃+* F} {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (t : ℕ) :
    controllerBranchLabel G t 0 0 = 0 := by
  ext c
  simp [controllerBranchLabel]

/-- Trajectory of controller canonical states driven by an input sequence $u : \mathbb{N} \to F^k$
starting from the zero initial state $s_0 = 0$. -/
@[expose] def controllerRunState {F : Type*} [Zero F] {k : ℕ} (ν : Fin k → ℕ)
    (u : ℕ → Fin k → F) : ℕ → ControllerState F ν
  | 0 => 0
  | t + 1 => controllerNextState ν (controllerRunState ν u t) (u t)

/-- Explicit stage formula for `PaperLib.SkewConvCode.controllerRunState` at time $t$. -/
theorem controllerRunState_apply {F : Type*} [Zero F] {k : ℕ} (ν : Fin k → ℕ)
    (u : ℕ → Fin k → F) (t : ℕ) (i : Fin k) (j : Fin (ν i)) :
    controllerRunState ν u t i j = if j.1 + 1 ≤ t then u (t - (j.1 + 1)) i else 0 := by
  induction t generalizing j with
  | zero =>
    have hnot : ¬ (j.1 + 1 ≤ 0) := by omega
    simp [controllerRunState, hnot]
  | succ t ih =>
    dsimp [controllerRunState, controllerNextState]
    split_ifs with hj hle
    · have ht1 : t + 1 - (j.1 + 1) = t := by omega
      rw [ht1]
    · omega
    · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero hj
      have hle' : (j.1 - 1) + 1 ≤ t := by omega
      rw [ih ⟨j.1 - 1, by omega⟩]
      simp only [hle', ↓reduceIte]
      have hsub : t - ((j.1 - 1) + 1) = t + 1 - (j.1 + 1) := by omega
      rw [hsub]
    · have hnot' : ¬ ((j.1 - 1) + 1 ≤ t) := by omega
      rw [ih ⟨j.1 - 1, by omega⟩]
      simp only [hnot', ↓reduceIte]

/-- At every time step $t \in \mathbb{N}$, the controller canonical encoder emits the exact
time-domain skew convolution block `skewConvEncode G u t`. -/
theorem controllerBranchLabel_controllerRunState {F : Type*} [Ring F] {θ : F ≃+* F} {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (u : ℕ → Fin k → F) (t : ℕ) :
    controllerBranchLabel G t (controllerRunState (rowDegree G) u t) (u t) =
      skewConvEncode G u t := by
  rw [skewConvEncode_eq_sum_range]
  ext c
  dsimp [controllerBranchLabel]
  simp only [Finset.sum_apply, Matrix.vecMul, dotProduct, mapMatrix_apply, coeffMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm :
      (u t i * (θ ^ t) ((G i c).coeff 0) +
        ∑ j : Fin (rowDegree G i),
          if j.1 + 1 ≤ t then
            controllerRunState (rowDegree G) u t i j *
              (θ ^ (t - (j.1 + 1))) ((G i c).coeff (j.1 + 1))
          else 0) =
        ∑ m ∈ Finset.range (rowDegree G i + 1),
          if m ≤ t then u (t - m) i * (θ ^ (t - m)) ((G i c).coeff m) else 0 := by
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    rw [add_comm]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [controllerRunState_apply]
    split_ifs with hjt
    · rfl
    · simp
  rw [hterm]
  let M := max t (rowDegree G i)
  have h1 :
      (∑ m ∈ Finset.range (rowDegree G i + 1),
          if m ≤ t then u (t - m) i * (θ ^ (t - m)) ((G i c).coeff m) else 0) =
        ∑ m ∈ Finset.range (M + 1),
          if m ≤ t then u (t - m) i * (θ ^ (t - m)) ((G i c).coeff m) else 0 := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun m hm hnot ↦ ?_
    rw [Finset.mem_range] at hm hnot
    have hdeg : (G i c).natDegree < m :=
      lt_of_le_of_lt (natDegree_le_rowDegree G i c) (by omega)
    have hcoeff0 : (G i c).coeff m = 0 :=
      TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt hdeg
    rw [hcoeff0, map_zero, mul_zero, ite_self]
  have h2 :
      (∑ s ∈ Finset.range (t + 1), u s i * (θ ^ s) ((G i c).coeff (t - s))) =
        ∑ m ∈ Finset.range (M + 1),
          if m ≤ t then u (t - m) i * (θ ^ (t - m)) ((G i c).coeff m) else 0 := by
    have hreindex :
        (∑ s ∈ Finset.range (t + 1), u s i * (θ ^ s) ((G i c).coeff (t - s))) =
          ∑ m ∈ Finset.range (t + 1),
            if m ≤ t then u (t - m) i * (θ ^ (t - m)) ((G i c).coeff m) else 0 := by
      refine Finset.sum_nbij' (fun s ↦ t - s) (fun m ↦ t - m)
        (fun s hs ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hs; omega))
        (fun m hm ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hm; omega))
        (fun s hs ↦ by rw [Finset.mem_range] at hs; omega)
        (fun m hm ↦ by rw [Finset.mem_range] at hm; omega)
        (fun s hs ↦ by
          rw [Finset.mem_range] at hs
          have hts : t - s ≤ t := Nat.sub_le t s
          simp only [hts, ↓reduceIte]
          have hss : t - (t - s) = s := by omega
          rw [hss])
    rw [hreindex]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun m hm hnot ↦ ?_
    rw [Finset.mem_range] at hm hnot
    have hmt : ¬ (m ≤ t) := by omega
    simp [hmt]
  exact h1.trans h2.symm

/-- Hamming weight of a single block $v \in F^n$ (number of nonzero coordinates). -/
@[expose] noncomputable def blockHammingWeight {F : Type*} [Zero F] {n : ℕ} (v : Fin n → F) :
    ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin n ↦ v j ≠ 0).card

@[simp]
theorem blockHammingWeight_zero {F : Type*} [Zero F] {n : ℕ} :
    blockHammingWeight (0 : Fin n → F) = 0 := by
  classical
  simp [blockHammingWeight]

/-- A block has positive Hamming weight iff it is nonzero. -/
theorem blockHammingWeight_pos_iff {F : Type*} [Zero F] {n : ℕ} (v : Fin n → F) :
    0 < blockHammingWeight v ↔ v ≠ 0 := by
  classical
  rw [blockHammingWeight, Finset.card_pos, Finset.Nonempty]
  simp [funext_iff]

/-- Express `blockHammingWeight` as a sum of indicator terms. -/
theorem blockHammingWeight_eq_sum_ite {F : Type*} [Zero F] {n : ℕ} (v : Fin n → F)
    [DecidablePred fun j : Fin n ↦ v j ≠ 0] :
    blockHammingWeight v = ∑ j : Fin n, if v j ≠ 0 then 1 else 0 := by
  classical
  rw [blockHammingWeight, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> rfl

/-- Express `blockHammingWeight` using any decidable nonzero predicate. -/
theorem blockHammingWeight_eq_card_filter {F : Type*} [Zero F] {n : ℕ} (v : Fin n → F)
    [DecidablePred fun j : Fin n ↦ v j ≠ 0] :
    blockHammingWeight v = (Finset.univ.filter fun j : Fin n ↦ v j ≠ 0).card :=
  (blockHammingWeight_eq_sum_ite v).trans (Finset.card_filter _ _).symm

/-- A path of length $\ell$ starting at time $t_0$ in the controller canonical trellis of
$G(D) \in F[D; \theta]^{k \times n}$. -/
@[ext]
structure TrellisPath {F : Type*} [Ring F] {θ : F ≃+* F} {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (t₀ ℓ : ℕ) where
  /-- Sequence of controller states along the $\ell$ edges. -/
  s : Fin (ℓ + 1) → ControllerState F (rowDegree G)
  /-- Input $k$-blocks driving each of the $\ell$ transitions. -/
  u : Fin ℓ → Fin k → F
  /-- Each edge follows `controllerNextState`. -/
  step_eq : ∀ step : Fin ℓ,
    s step.succ = controllerNextState (rowDegree G) (s step.castSucc) (u step)

/-- Branch output block $v_{t_0 + \mathrm{step}} \in F^n$ along edge `step` of a trellis path. -/
@[expose] noncomputable def TrellisPath.branchLabel {F : Type*} [Ring F] {θ : F ≃+* F}
    {k n t₀ ℓ : ℕ} {G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)}
    (p : TrellisPath G t₀ ℓ) (step : Fin ℓ) : Fin n → F :=
  controllerBranchLabel G (t₀ + step.1) (p.s step.castSucc) (p.u step)

/-- Definitional unfolding of `PaperLib.SkewConvCode.TrellisPath.branchLabel`. -/
theorem TrellisPath.branchLabel_def {F : Type*} [Ring F] {θ : F ≃+* F} {k n t₀ ℓ : ℕ}
    {G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)} (p : TrellisPath G t₀ ℓ)
    (step : Fin ℓ) :
    p.branchLabel step = controllerBranchLabel G (t₀ + step.1) (p.s step.castSucc) (p.u step) :=
  rfl

/-- Total Hamming weight of a trellis path (sum of branch Hamming weights). -/
@[expose] noncomputable def TrellisPath.weight {F : Type*} [Ring F] {θ : F ≃+* F} {k n t₀ ℓ : ℕ}
    {G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)} (p : TrellisPath G t₀ ℓ) : ℕ :=
  ∑ step : Fin ℓ, blockHammingWeight (p.branchLabel step)

/-- Definitional unfolding of `PaperLib.SkewConvCode.TrellisPath.weight`. -/
theorem TrellisPath.weight_def {F : Type*} [Ring F] {θ : F ≃+* F} {k n t₀ ℓ : ℕ}
    {G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)} (p : TrellisPath G t₀ ℓ) :
    p.weight = ∑ step : Fin ℓ, blockHammingWeight (p.branchLabel step) :=
  rfl

/-- An $\ell$-loop ($\ell \ge 1$) is a trellis path starting at state $0$, ending at state $0$, and
containing no zero-weight edge from state $0$ to state $0$. -/
@[expose] def TrellisPath.IsLoop {F : Type*} [Ring F] {θ : F ≃+* F} {k n t₀ ℓ : ℕ}
    {G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)} (p : TrellisPath G t₀ ℓ) : Prop :=
  0 < ℓ ∧ p.s 0 = 0 ∧ p.s ⟨ℓ, Nat.lt_succ_self ℓ⟩ = 0 ∧
    ∀ step : Fin ℓ, ¬ (p.s step.castSucc = 0 ∧ p.s step.succ = 0 ∧ p.branchLabel step = 0)

/-- Definitional unfolding of `PaperLib.SkewConvCode.TrellisPath.IsLoop`. -/
theorem TrellisPath.isLoop_def {F : Type*} [Ring F] {θ : F ≃+* F} {k n t₀ ℓ : ℕ}
    {G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)} (p : TrellisPath G t₀ ℓ) :
    p.IsLoop =
      (0 < ℓ ∧ p.s 0 = 0 ∧ p.s ⟨ℓ, Nat.lt_succ_self ℓ⟩ = 0 ∧
        ∀ step : Fin ℓ,
          ¬ (p.s step.castSucc = 0 ∧ p.s step.succ = 0 ∧ p.branchLabel step = 0)) :=
  rfl

/-- The $\ell$-th order active burst distance $d_\ell^{\mathrm{b}} \in \mathbb{N}_\infty$ of a
skew polynomial generator matrix $G(D)$, defined as the minimum Hamming weight over all
$\ell$-loops in the controller canonical trellis. -/
@[expose] noncomputable def activeBurstDistance {F : Type*} [Ring F] {θ : F ≃+* F} {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (ℓ : ℕ) : ℕ∞ :=
  sInf { w : ℕ∞ | ∃ (t₀ : ℕ) (p : TrellisPath G t₀ ℓ), p.IsLoop ∧ (p.weight : ℕ∞) = w }

/-- Definitional unfolding of `PaperLib.SkewConvCode.activeBurstDistance`. -/
theorem activeBurstDistance_def {F : Type*} [Ring F] {θ : F ≃+* F} {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (ℓ : ℕ) :
    activeBurstDistance G ℓ =
      sInf { w : ℕ∞ | ∃ (t₀ : ℕ) (p : TrellisPath G t₀ ℓ), p.IsLoop ∧ (p.weight : ℕ∞) = w } :=
  rfl

/-- Any $\ell$-loop upper-bounds the $\ell$-th order active burst distance. -/
theorem activeBurstDistance_le {F : Type*} [Ring F] {θ : F ≃+* F} {k n t₀ ℓ : ℕ}
    {G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)} {p : TrellisPath G t₀ ℓ}
    (hp : p.IsLoop) :
    activeBurstDistance G ℓ ≤ p.weight :=
  sInf_le ⟨t₀, p, hp, rfl⟩

/-- Lower-bound characterization of `PaperLib.SkewConvCode.activeBurstDistance`. -/
theorem le_activeBurstDistance_iff {F : Type*} [Ring F] {θ : F ≃+* F} {k n : ℕ}
    {G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)} {ℓ : ℕ} {d : ℕ∞} :
    d ≤ activeBurstDistance G ℓ ↔
      ∀ (t₀ : ℕ) (p : TrellisPath G t₀ ℓ), p.IsLoop → d ≤ p.weight := by
  rw [activeBurstDistance_def, le_sInf_iff]
  refine ⟨fun h t₀ p hp ↦ h (p.weight : ℕ∞) ⟨t₀, p, hp, rfl⟩, ?_⟩
  rintro h w ⟨t₀, p, hp, rfl⟩
  exact h t₀ p hp

/-- Asymptotic slope $\sigma = \lim_{\ell \to \infty} d_\ell^{\mathrm{b}} / \ell$ of the active
burst distance (requiring $d_\ell^{\mathrm{b}} < \top$ for all sufficiently large $\ell$). -/
@[expose] def HasAsymptoticSlope {F : Type*} [Ring F] {θ : F ≃+* F} {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (σ : ℝ) : Prop :=
  (∀ᶠ ℓ in Filter.atTop, activeBurstDistance G ℓ ≠ ⊤) ∧
    Filter.Tendsto (fun ℓ : ℕ ↦ ((activeBurstDistance G ℓ).toNat : ℝ) / (ℓ : ℝ))
      Filter.atTop (nhds σ)

/-- Definitional unfolding of `PaperLib.SkewConvCode.HasAsymptoticSlope`. -/
theorem hasAsymptoticSlope_def {F : Type*} [Ring F] {θ : F ≃+* F} {k n : ℕ}
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (σ : ℝ) :
    HasAsymptoticSlope G σ =
      ((∀ᶠ ℓ in Filter.atTop, activeBurstDistance G ℓ ≠ ⊤) ∧
        Filter.Tendsto (fun ℓ : ℕ ↦ ((activeBurstDistance G ℓ).toNat : ℝ) / (ℓ : ℝ))
          Filter.atTop (nhds σ)) :=
  rfl

private lemma sum_blockHammingWeight {F : Type*} [Zero F] {n : ℕ}
    (v : ℕ → Fin n → F) (N : ℕ) [∀ t c, Decidable (v t c ≠ 0)] :
    (∑ t ∈ Finset.range N, blockHammingWeight (v t)) =
      ∑ c : Fin n, ((Finset.range N).filter fun t ↦ v t c ≠ 0).card := by
  simp_rw [blockHammingWeight_eq_sum_ite, Finset.card_filter]
  exact Finset.sum_comm

private lemma wordWeight_ofPoly_vec_eq_sum {F : Type*} [DivisionRing F] {θ : F ≃+* F} {n : ℕ}
    (vp : Fin n → SkewPolynomialRing F θ) (N : ℕ) (hN : ∀ c, (vp c).natDegree < N) :
    wordWeight (fun c ↦ SkewFractionField.ofPoly (vp c)) =
      ((∑ t ∈ Finset.range N, blockHammingWeight (fun c ↦ (vp c).coeff t) : ℕ) : ℕ∞) := by
  classical
  have hsingle : ∀ c : Fin n,
      (SkewFractionField.ofPoly (vp c) : SkewFractionField F θ).hammingWeight =
        (((Finset.range N).filter fun t ↦ (vp c).coeff t ≠ 0).card : ℕ∞) := by
    intro c
    rw [SkewFractionField.hammingWeight_def, SkewLaurentSeries.hammingWeight_def,
      SkewFractionField.toLaurentSeries_ofPoly]
    have himg :
        (vp c).toLaurentSeries.support =
          (((Finset.range N).filter fun t ↦ (vp c).coeff t ≠ 0).image
            (fun t : ℕ ↦ Multiplicative.ofAdd (t : ℤ)) : Set (Multiplicative ℤ)) := by
      ext s
      obtain ⟨z, rfl⟩ := Multiplicative.ofAdd.surjective s
      rw [Finset.mem_coe, Finset.mem_image]
      simp only [Finset.mem_filter, Finset.mem_range]
      cases z with
      | ofNat t =>
        change (vp c).toLaurentSeries.coeff (Multiplicative.ofAdd (t : ℤ)) ≠ 0 ↔ _
        rw [SkewPolynomialRing.coeff_toLaurentSeries_ofNat]
        refine ⟨fun ht ↦ ⟨t, ⟨?_, ht⟩, rfl⟩, ?_⟩
        · by_contra hlt
          exact ht (TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt
            (lt_of_lt_of_le (hN c) (not_lt.mp hlt)))
        · rintro ⟨t', ht', heq⟩
          have htt' : t' = t := Int.ofNat.inj (Multiplicative.ofAdd.injective heq)
          exact htt' ▸ ht'.2
      | negSucc k =>
        have h0 : (vp c).toLaurentSeries.coeff (Multiplicative.ofAdd (Int.negSucc k)) = 0 :=
          SkewPolynomialRing.coeff_toLaurentSeries_negSucc (vp c) k
        refine ⟨fun hne ↦ (hne h0).elim, ?_⟩
        rintro ⟨t', _, heq⟩
        have hzeq := Multiplicative.ofAdd.injective heq
        omega
    rw [himg, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard]
    congr 1
    exact Finset.card_image_of_injective _
      (fun a b hab ↦ Int.ofNat.inj (Multiplicative.ofAdd.injective hab))
  rw [wordWeight_def]
  simp_rw [hsingle, ← Nat.cast_sum]
  congr 1
  exact (sum_blockHammingWeight (fun t c ↦ (vp c).coeff t) N).symm

private lemma coeff_polyWord_lt_natDegree {F : Type*} [Ring F] (θ : F ≃+* F)
    (f : ℕ → F) (N : ℕ) (hN : 0 < N) :
    (∑ t ∈ Finset.range N,
        SkewPolynomialRing.monomial t (f t) : SkewPolynomialRing F θ).natDegree < N := by
  refine lt_of_le_of_lt ?_ (Nat.sub_lt hN Nat.zero_lt_one)
  refine TauCeti.OreExtension.natDegree_le_iff.mpr fun m hm ↦ ?_
  change TauCeti.OreExtension.coeff
    (∑ t ∈ Finset.range N, SkewPolynomialRing.monomial t (f t)) m = 0
  rw [TauCeti.OreExtension.finsetSum_coeff]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  rw [Finset.mem_range] at ht
  change (SkewPolynomialRing.monomial t (f t) : SkewPolynomialRing F θ).coeff m = 0
  rw [SkewPolynomialRing.coeff_monomial, ite_eq_right]
  intro htm
  omega

private def loopInput {F : Type*} [Ring F] {θ : F ≃+* F} {k n t₀ ℓ : ℕ}
    {G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)} (p : TrellisPath G t₀ ℓ) (t : ℕ) :
    Fin k → F :=
  if h : t₀ ≤ t ∧ t < t₀ + ℓ then p.u ⟨t - t₀, by omega⟩ else 0

private lemma loopInput_of_mem {F : Type*} [Ring F] {θ : F ≃+* F} {k n t₀ ℓ : ℕ}
    {G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)} (p : TrellisPath G t₀ ℓ) {t : ℕ}
    (ht : t₀ ≤ t ∧ t < t₀ + ℓ) :
    loopInput p t = p.u ⟨t - t₀, by omega⟩ := by
  simp [loopInput, ht]

private lemma loopInput_of_not_mem {F : Type*} [Ring F] {θ : F ≃+* F} {k n t₀ ℓ : ℕ}
    {G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)} (p : TrellisPath G t₀ ℓ) {t : ℕ}
    (ht : ¬ (t₀ ≤ t ∧ t < t₀ + ℓ)) :
    loopInput p t = 0 := by
  simp [loopInput, ht]

/-- When $G_0 = \mathrm{coeffMatrix}\, G\, 0$ has full row rank $k$, every $\ell$-loop
($\ell \ge 1$) yields a nonzero finite-weight polynomial codeword of equal weight, so
$$d_f(\mathrm{leftRowSpan}(G)) \le d_\ell^{\mathrm{b}}(G).$$ -/
theorem freeDistance_le_activeBurstDistance {F : Type*} [Field F] {θ : F ≃+* F}
    {k n : ℕ} {G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)}
    (hG0 : LinearIndependent F (fun i : Fin k ↦ coeffMatrix G 0 i))
    {ℓ : ℕ} (hℓ : 0 < ℓ) :
    freeDistance (leftRowSpan (ofPolyMatrix G)) ≤ activeBurstDistance G ℓ := by
  classical
  rw [le_activeBurstDistance_iff]
  intro t₀ p hp
  have hrun_zero : ∀ t ≤ t₀, controllerRunState (rowDegree G) (loopInput p) t = 0 := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have hu0 : loopInput p t = 0 := loopInput_of_not_mem p (by omega)
      rw [controllerRunState, ih (by omega), hu0, controllerNextState_zero]
  have hrun_step : ∀ (step : ℕ) (hstep : step ≤ ℓ),
      controllerRunState (rowDegree G) (loopInput p) (t₀ + step) =
        p.s ⟨step, Nat.lt_succ_of_le hstep⟩ := by
    intro step hstep
    induction step with
    | zero =>
      rw [add_zero, hrun_zero t₀ le_rfl]
      exact hp.2.1.symm
    | succ step ih =>
      have hstep_lt : step < ℓ := by omega
      have hu_eq : loopInput p (t₀ + step) = p.u ⟨step, hstep_lt⟩ := by
        rw [loopInput_of_mem p ⟨Nat.le_add_right t₀ step, by omega⟩]
        exact congrArg p.u (Fin.ext (Nat.add_sub_cancel_left t₀ step))
      have hadd : t₀ + (step + 1) = (t₀ + step) + 1 := by omega
      rw [hadd, controllerRunState, ih (by omega), hu_eq]
      exact (p.step_eq ⟨step, hstep_lt⟩).symm
  have hv_lt : ∀ t < t₀, skewConvEncode G (loopInput p) t = 0 := by
    intro t ht
    rw [← controllerBranchLabel_controllerRunState, hrun_zero t ht.le,
      loopInput_of_not_mem p (by omega), controllerBranchLabel_zero]
  have hv_mid :
      ∀ step : Fin ℓ, skewConvEncode G (loopInput p) (t₀ + step.1) = p.branchLabel step := by
    intro step
    rw [← controllerBranchLabel_controllerRunState,
      hrun_step step.1 (Nat.le_of_lt step.2),
      loopInput_of_mem p ⟨Nat.le_add_right t₀ step.1, by omega⟩]
    have hidx : (⟨t₀ + step.1 - t₀, by omega⟩ : Fin ℓ) = step :=
      Fin.ext (Nat.add_sub_cancel_left t₀ step.1)
    rw [hidx]
    rfl
  have hv_ge : ∀ t, t₀ + ℓ ≤ t → skewConvEncode G (loopInput p) t = 0 := by
    intro t ht
    rw [← controllerBranchLabel_controllerRunState]
    ext c
    dsimp [controllerBranchLabel]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [loopInput_of_not_mem p (by omega), Pi.zero_apply, zero_mul, zero_add]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hjt
    · rw [controllerRunState_apply]
      simp only [hjt, ↓reduceIte]
      have hterm0 : loopInput p (t - (j.1 + 1)) i = 0 := by
        by_cases hlt : t - (j.1 + 1) < t₀ + ℓ
        · have hs_end : controllerRunState (rowDegree G) (loopInput p) (t₀ + ℓ) = 0 :=
            (hrun_step ℓ le_rfl).trans hp.2.2.1
          let j' : ℕ := (t₀ + ℓ) - (t - (j.1 + 1)) - 1
          have hj'_lt : j' < rowDegree G i := by omega
          have hj'_le : j' + 1 ≤ t₀ + ℓ := by omega
          have hsub_end : (t₀ + ℓ) - (j' + 1) = t - (j.1 + 1) := by omega
          have h0 := congrArg (fun st : ControllerState F (rowDegree G) ↦ st i ⟨j', hj'_lt⟩)
            hs_end
          rw [controllerRunState_apply, controllerState_zero_apply] at h0
          simp only [hj'_le, ↓reduceIte, hsub_end] at h0
          exact h0
        · rw [loopInput_of_not_mem p (by omega), Pi.zero_apply]
      rw [hterm0, zero_mul]
    · rfl
  let N := t₀ + ℓ
  have hN_pos : 0 < N := by omega
  let up : Fin k → SkewPolynomialRing F θ := polyWord θ (loopInput p) N
  let uQ : Fin k → SkewFractionField F θ := fun i ↦ SkewFractionField.ofPoly (up i)
  let vQ : Fin n → SkewFractionField F θ := Matrix.vecMul uQ (ofPolyMatrix G)
  have hvQ_mem : vQ ∈ leftRowSpan (ofPolyMatrix G) :=
    (mem_leftRowSpan_iff (ofPolyMatrix G) vQ).mpr ⟨uQ, rfl⟩
  let vp : Fin n → SkewPolynomialRing F θ :=
    fun c ↦ ∑ t ∈ Finset.range N,
      SkewPolynomialRing.monomial t (skewConvEncode G (loopInput p) t c)
  have huQ_causal : ∀ i, (uQ i).IsCausal :=
    fun i ↦ SkewFractionField.isCausal_ofPoly (up i)
  have hvQ_causal : ∀ c, (vQ c).IsCausal :=
    fun c ↦ isCausal_vecMul_ofPolyMatrix G huQ_causal c
  have huSeq_seq : (fun s i ↦ (uQ i).seqCoeff s) = loopInput p := by
    ext s i
    rw [SkewFractionField.seqCoeff_ofPoly, coeff_polyWord]
    split_ifs with hs
    · rfl
    · rw [loopInput_of_not_mem p (by omega), Pi.zero_apply]
  have hvQ_eq_vp : vQ = fun c ↦ SkewFractionField.ofPoly (vp c) := by
    ext c
    refine SkewFractionField.eq_of_isCausal_of_seqCoeff_eq (hvQ_causal c)
      (SkewFractionField.isCausal_ofPoly (vp c)) fun t ↦ ?_
    rw [seqCoeff_vecMul_ofPolyMatrix G huQ_causal, huSeq_seq,
      SkewFractionField.seqCoeff_ofPoly]
    change skewConvEncode G (loopInput p) t c = TauCeti.OreExtension.coeff
      (∑ s ∈ Finset.range N,
        SkewPolynomialRing.monomial s (skewConvEncode G (loopInput p) s c)) t
    rw [TauCeti.OreExtension.finsetSum_coeff]
    by_cases ht : t < N
    · rw [Finset.sum_eq_single t]
      · change skewConvEncode G (loopInput p) t c =
          (SkewPolynomialRing.monomial t (skewConvEncode G (loopInput p) t c) :
            SkewPolynomialRing F θ).coeff t
        simp
      · intro s _ hst
        change (SkewPolynomialRing.monomial s (skewConvEncode G (loopInput p) s c) :
          SkewPolynomialRing F θ).coeff t = 0
        simp [hst]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr ht)).elim
    · rw [hv_ge t (not_lt.mp ht), Pi.zero_apply]
      symm
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsN : s < N := Finset.mem_range.mp hs
      change (SkewPolynomialRing.monomial s (skewConvEncode G (loopInput p) s c) :
        SkewPolynomialRing F θ).coeff t = 0
      simp [show s ≠ t by omega]
  have hvQ_weight : wordWeight vQ = (p.weight : ℕ∞) := by
    rw [hvQ_eq_vp, wordWeight_ofPoly_vec_eq_sum vp N
      (fun c ↦ coeff_polyWord_lt_natDegree θ
        (fun t ↦ skewConvEncode G (loopInput p) t c) N hN_pos)]
    congr 1
    have hcoeff_vp :
        ∀ t < N, (fun c ↦ (vp c).coeff t) = skewConvEncode G (loopInput p) t := by
      intro t ht
      ext c
      change TauCeti.OreExtension.coeff
        (∑ s ∈ Finset.range N,
          SkewPolynomialRing.monomial s (skewConvEncode G (loopInput p) s c)) t = _
      rw [TauCeti.OreExtension.finsetSum_coeff, Finset.sum_eq_single t]
      · change (SkewPolynomialRing.monomial t (skewConvEncode G (loopInput p) t c) :
          SkewPolynomialRing F θ).coeff t = _
        simp
      · intro s _ hst
        change (SkewPolynomialRing.monomial s (skewConvEncode G (loopInput p) s c) :
          SkewPolynomialRing F θ).coeff t = 0
        simp [hst]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr ht)).elim
    rw [Finset.sum_range_add]
    have hzero_pref :
        (∑ x ∈ Finset.range t₀, blockHammingWeight (fun c ↦ (vp c).coeff x)) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        have ht_lt : t < t₀ := Finset.mem_range.mp ht
        rw [hcoeff_vp t (by omega), hv_lt t ht_lt, blockHammingWeight_zero]
    rw [hzero_pref, zero_add, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun step _ ↦ ?_
    rw [hcoeff_vp (t₀ + step.1) (by omega), hv_mid step]
  have hvQ_ne : vQ ≠ 0 := by
    intro hvQ0
    have hv_zero : ∀ t : ℕ, skewConvEncode G (loopInput p) t = 0 := by
      intro t
      ext c
      have hseq0 := congrArg (fun v : Fin n → SkewFractionField F θ ↦ (v c).seqCoeff t) hvQ0
      rw [seqCoeff_vecMul_ofPolyMatrix G huQ_causal, huSeq_seq] at hseq0
      simpa using hseq0
    have hu_zero : ∀ t : ℕ, loopInput p t = 0 := by
      intro t
      induction t using Nat.strongRecOn with
      | ind t ih =>
        have ht0 := hv_zero t
        rw [skewConvEncode_eq_sum_range, Finset.sum_range_succ] at ht0
        have hpref :
            (∑ s ∈ Finset.range t,
              Matrix.vecMul (loopInput p s) (mapMatrix (θ ^ s) (coeffMatrix G (t - s)))) = 0 :=
          Finset.sum_eq_zero fun s hs ↦ by
            rw [ih s (Finset.mem_range.mp hs), Matrix.zero_vecMul]
        rw [hpref, zero_add, Nat.sub_self] at ht0
        have hli := linearIndependent_rows_coeffMatrix_zero_pow G hG0 t
        rw [Fintype.linearIndependent_iff] at hli
        have hcomb :
            (∑ i : Fin k, loopInput p t i • (mapMatrix (θ ^ t) (coeffMatrix G 0)) i) = 0 := by
          ext c
          have hc := congrArg (fun v : Fin n → F ↦ v c) ht0
          simpa [Matrix.vecMul, dotProduct] using hc
        exact funext (hli (loopInput p t) hcomb)
    have hpu0 : ∀ step : Fin ℓ, p.u step = 0 := by
      intro step
      have hu := hu_zero (t₀ + step.1)
      rw [loopInput_of_mem p ⟨Nat.le_add_right t₀ step.1, by omega⟩] at hu
      have hidx : (⟨t₀ + step.1 - t₀, by omega⟩ : Fin ℓ) = step :=
        Fin.ext (Nat.add_sub_cancel_left t₀ step.1)
      rwa [hidx] at hu
    have hps0 : ∀ (step : ℕ) (hstep : step ≤ ℓ), p.s ⟨step, Nat.lt_succ_of_le hstep⟩ = 0 := by
      intro step hstep
      induction step with
      | zero => exact hp.2.1
      | succ step ih =>
        have hlt : step < ℓ := by omega
        have hsucc : (⟨step + 1, Nat.lt_succ_of_le hstep⟩ : Fin (ℓ + 1)) =
            (⟨step, hlt⟩ : Fin ℓ).succ := rfl
        rw [hsucc, p.step_eq ⟨step, hlt⟩]
        change controllerNextState (rowDegree G) (p.s ⟨step, Nat.lt_succ_of_lt hlt⟩)
          (p.u ⟨step, hlt⟩) = 0
        rw [ih (by omega), hpu0 ⟨step, hlt⟩, controllerNextState_zero]
    let step0 : Fin ℓ := ⟨0, hℓ⟩
    have hloop0 := hp.2.2.2 step0
    apply hloop0
    refine ⟨hp.2.1, ?_, ?_⟩
    · have h1 : step0.succ = ⟨1, Nat.lt_succ_of_le hℓ⟩ := rfl
      rw [h1]
      exact hps0 1 hℓ
    · dsimp [TrellisPath.branchLabel]
      rw [show step0.castSucc = (0 : Fin (ℓ + 1)) from rfl, hp.2.1, hpu0 step0,
        controllerBranchLabel_zero]
  exact (freeDistance_le hvQ_mem hvQ_ne).trans_eq hvQ_weight

end ControllerTrellis

/-! ### General $\tau$-blocking into fixed convolutional codes -/

section Blocking

variable {F : Type*} [Ring F] {θ : F ≃+* F} {k n : ℕ}

/-- The $\tau$-blocked polynomial generator matrix
$$\widehat{G}(D) \in F[D]^{(\tau k) \times (\tau n)}$$
of a skew polynomial matrix $G(D) \in F[D; \theta]^{k \times n}$: at block row $(a, x) \in
\mathrm{Fin}\, \tau \times \mathrm{Fin}\, k$ and block column $(r, y) \in \mathrm{Fin}\, \tau
\times \mathrm{Fin}\, n$,
$$\widehat{G}_{(a, x), (r, y)}(D) = \sum_{\substack{d \ge 0 \\ d \tau + r \ge a}}
  \theta^a\big((G_{d \tau + r - a})_{xy}\big) D^d.$$ -/
@[expose] noncomputable def blockedPolyMatrix (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (τ : ℕ) : Matrix (Fin (τ * k)) (Fin (τ * n)) (Polynomial F) :=
  Matrix.of fun rc cc ↦
    let ax := finProdFinEquiv.symm rc
    let ry := finProdFinEquiv.symm cc
    ∑ d ∈ Finset.range (memory G + 1),
      if ax.1.1 ≤ d * τ + ry.1.1 then
        Polynomial.monomial d ((θ ^ ax.1.1) ((G ax.2 ry.2).coeff (d * τ + ry.1.1 - ax.1.1)))
      else 0

private lemma polynomial_coeff_sum {R : Type*} [Semiring R] {ι : Type*}
    (s : Finset ι) (f : ι → Polynomial R) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

@[simp, grind =]
theorem coeff_blockedPolyMatrix (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (τ : ℕ) (a : Fin τ) (x : Fin k) (r : Fin τ) (y : Fin n) (d : ℕ) :
    (blockedPolyMatrix G τ (finProdFinEquiv (a, x)) (finProdFinEquiv (r, y))).coeff d =
      if a.1 ≤ d * τ + r.1 then
        (θ ^ a.1) ((G x y).coeff (d * τ + r.1 - a.1))
      else 0 := by
  have hτ_pos : 0 < τ := lt_of_le_of_lt (Nat.zero_le a.1) a.isLt
  dsimp [blockedPolyMatrix]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, polynomial_coeff_sum]
  by_cases hd : d < memory G + 1
  · rw [Finset.sum_eq_single d]
    · split_ifs with had
      · simp
      · simp
    · intro d' _ hd'
      split_ifs
      · simp [Polynomial.coeff_monomial, hd']
      · simp
    · intro hnot
      exact (hnot (Finset.mem_range.mpr hd)).elim
  · have hge : memory G + 1 ≤ d := not_lt.mp hd
    have had : a.1 ≤ d * τ + r.1 := by
      have ha_lt : a.1 + 1 ≤ τ := a.isLt
      have hmul : 1 * τ ≤ d * τ := Nat.mul_le_mul_right τ (by omega)
      omega
    simp only [had, ↓reduceIte]
    have hgt_mem : memory G < d * τ + r.1 - a.1 := by
      have _ha_lt : a.1 + 1 ≤ τ := a.isLt
      have hmul : (memory G + 1) * τ ≤ d * τ := Nat.mul_le_mul_right τ hge
      have hsucc : (memory G + 1) * τ = memory G * τ + τ := Nat.succ_mul (memory G) τ
      have hτ1 : memory G * 1 ≤ memory G * τ := Nat.mul_le_mul_left (memory G) hτ_pos
      omega
    have hcoeff0 : (G x y).coeff (d * τ + r.1 - a.1) = 0 :=
      TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_le_memory G x y) hgt_mem)
    rw [hcoeff0, map_zero]
    refine Finset.sum_eq_zero fun d' hd' ↦ ?_
    have hd'_lt : d' < memory G + 1 := Finset.mem_range.mp hd'
    split_ifs
    · simp [Polynomial.coeff_monomial, show d' ≠ d by omega]
    · simp

/-- Definitional unfolding of `PaperLib.SkewConvCode.blockedPolyMatrix`. -/
theorem blockedPolyMatrix_def (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (τ : ℕ) :
    blockedPolyMatrix G τ =
      Matrix.of fun rc cc ↦
        let ax := finProdFinEquiv.symm rc
        let ry := finProdFinEquiv.symm cc
        ∑ d ∈ Finset.range (memory G + 1),
          if ax.1.1 ≤ d * τ + ry.1.1 then
            Polynomial.monomial d ((θ ^ ax.1.1) ((G ax.2 ry.2).coeff (d * τ + ry.1.1 - ax.1.1)))
          else 0 :=
  rfl

/-- Lift the $\tau$-blocked polynomial matrix `blockedPolyMatrix G τ` over a commutative ring $F$
to an untwisted skew polynomial matrix over `SkewPolynomialRing F (RingEquiv.refl F)`. -/
@[expose] noncomputable def blockedSkewPolyMatrix {K : Type*} [CommRing K] {α : K ≃+* K}
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing K α)) (τ : ℕ) :
    Matrix (Fin (τ * k)) (Fin (τ * n)) (SkewPolynomialRing K (RingEquiv.refl K)) :=
  (blockedPolyMatrix G τ).map PaperLib.SkewPolynomialRing.untwistedEquivPolynomial.symm

/-- Definitional unfolding of `PaperLib.SkewConvCode.blockedSkewPolyMatrix`. -/
theorem blockedSkewPolyMatrix_def {K : Type*} [CommRing K] {α : K ≃+* K}
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing K α)) (τ : ℕ) :
    blockedSkewPolyMatrix G τ =
      (blockedPolyMatrix G τ).map PaperLib.SkewPolynomialRing.untwistedEquivPolynomial.symm :=
  rfl

/-- Re-block an $\mathbb{N}$-indexed sequence $u : \mathbb{N} \to F^k$ into blocks of length
$\tau k$ by setting $\widehat{u}_b(a, x) = u_{b \tau + a}(x)$. -/
@[expose] def blockedSeq {F : Type*} {k : ℕ} (u : ℕ → Fin k → F) (τ : ℕ) (b : ℕ) :
    Fin (τ * k) → F :=
  fun rc ↦
    let ax := finProdFinEquiv.symm rc
    u (b * τ + ax.1.1) ax.2

@[simp, grind =]
theorem blockedSeq_apply {F : Type*} {k : ℕ} (u : ℕ → Fin k → F) (τ : ℕ) (b : ℕ)
    (a : Fin τ) (x : Fin k) :
    blockedSeq u τ b (finProdFinEquiv (a, x)) = u (b * τ + a.1) x := by
  dsimp [blockedSeq]
  rw [Equiv.symm_apply_apply]

/-- Time-domain convolution for an ordinary fixed polynomial matrix
$H(D) \in F[D]^{K \times N}$. -/
@[expose] noncomputable def polyConvEncode {K N : ℕ}
    (H : Matrix (Fin K) (Fin N) (Polynomial F)) (w : ℕ → Fin K → F) (b : ℕ) : Fin N → F :=
  ∑ d ∈ Finset.range (b + 1),
    Matrix.vecMul (w (b - d)) (Matrix.of fun r c ↦ (H r c).coeff d)

/-- Definitional unfolding of `PaperLib.SkewConvCode.polyConvEncode`. -/
theorem polyConvEncode_def {K N : ℕ}
    (H : Matrix (Fin K) (Fin N) (Polynomial F)) (w : ℕ → Fin K → F) (b : ℕ) :
    polyConvEncode H w b =
      ∑ d ∈ Finset.range (b + 1),
        Matrix.vecMul (w (b - d)) (Matrix.of fun r c ↦ (H r c).coeff d) :=
  rfl

/-- $\tau$-blocking theorem: when $G(D) \in F[D; \theta]^{k \times n}$ is $\tau$-periodic
($\theta^\tau(G_j) = G_j$ for all $j$), the fixed convolutional encoder `blockedPolyMatrix G τ`
driven by `blockedSeq u τ` produces at block step $b$ and phase $r \in \mathrm{Fin}\, \tau$ the
exact time-varying skew convolution block `skewConvEncode G u (b * τ + r)`. -/
theorem polyConvEncode_blockedPolyMatrix
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (τ : ℕ)
    (hper : ∀ j : ℕ, mapMatrix (θ ^ τ) (coeffMatrix G j) = coeffMatrix G j)
    (u : ℕ → Fin k → F) (b : ℕ) (r : Fin τ) (y : Fin n) :
    polyConvEncode (blockedPolyMatrix G τ) (blockedSeq u τ) b (finProdFinEquiv (r, y)) =
      skewConvEncode G u (b * τ + r.1) y := by
  have hτ_pos : 0 < τ := lt_of_le_of_lt (Nat.zero_le r.1) r.isLt
  rw [polyConvEncode, skewConvEncode_eq_sum_range]
  simp only [Finset.sum_apply, Matrix.vecMul, dotProduct, Matrix.of_apply, mapMatrix_apply,
    coeffMatrix_apply]
  have hL :
      (∑ d ∈ Finset.range (b + 1),
          ∑ rc : Fin (τ * k),
            blockedSeq u τ (b - d) rc *
              (blockedPolyMatrix G τ rc (finProdFinEquiv (r, y))).coeff d) =
        ∑ d ∈ Finset.range (b + 1), ∑ a : Fin τ, ∑ x : Fin k,
          if a.1 ≤ d * τ + r.1 then
            u ((b - d) * τ + a.1) x * (θ ^ a.1) ((G x y).coeff (d * τ + r.1 - a.1))
          else 0 := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Fintype.sum_equiv finProdFinEquiv.symm _
      (fun ax : Fin τ × Fin k ↦
        u ((b - d) * τ + ax.1.1) ax.2 *
          (if ax.1.1 ≤ d * τ + r.1 then
            (θ ^ ax.1.1) ((G ax.2 y).coeff (d * τ + r.1 - ax.1.1))
          else 0))
      (fun rc ↦ by
        obtain ⟨⟨a, x⟩, rfl⟩ := finProdFinEquiv.surjective rc
        simp [blockedSeq, coeff_blockedPolyMatrix])]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> simp
  rw [hL]
  have hswap :
      (∑ d ∈ Finset.range (b + 1), ∑ a : Fin τ, ∑ x : Fin k,
          if a.1 ≤ d * τ + r.1 then
            u ((b - d) * τ + a.1) x * (θ ^ a.1) ((G x y).coeff (d * τ + r.1 - a.1))
          else 0) =
        ∑ x : Fin k, ∑ da ∈ Finset.range (b + 1) ×ˢ (Finset.univ : Finset (Fin τ)),
          if da.2.1 ≤ da.1 * τ + r.1 then
            u ((b - da.1) * τ + da.2.1) x * (θ ^ da.2.1) ((G x y).coeff (da.1 * τ + r.1 - da.2.1))
          else 0 := by
    rw [Finset.sum_comm]
    have hinner : ∀ a : Fin τ,
        (∑ d ∈ Finset.range (b + 1), ∑ x : Fin k,
          if a.1 ≤ d * τ + r.1 then
            u ((b - d) * τ + a.1) x * (θ ^ a.1) ((G x y).coeff (d * τ + r.1 - a.1))
          else 0) =
        ∑ x : Fin k, ∑ d ∈ Finset.range (b + 1),
          if a.1 ≤ d * τ + r.1 then
            u ((b - d) * τ + a.1) x * (θ ^ a.1) ((G x y).coeff (d * τ + r.1 - a.1))
          else 0 :=
      fun a ↦ Finset.sum_comm
    simp_rw [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_product]
    exact Finset.sum_comm
  rw [hswap,
    Finset.sum_comm (s := Finset.range (b * τ + r.1 + 1)) (t := (Finset.univ : Finset (Fin k)))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hfilt :
      (∑ da ∈ (Finset.range (b + 1) ×ˢ (Finset.univ : Finset (Fin τ))).filter
          (fun da : ℕ × Fin τ ↦ da.2.1 ≤ da.1 * τ + r.1),
          u ((b - da.1) * τ + da.2.1) x * (θ ^ da.2.1) ((G x y).coeff (da.1 * τ + r.1 - da.2.1))) =
        ∑ da ∈ Finset.range (b + 1) ×ˢ (Finset.univ : Finset (Fin τ)),
          if da.2.1 ≤ da.1 * τ + r.1 then
            u ((b - da.1) * τ + da.2.1) x * (θ ^ da.2.1) ((G x y).coeff (da.1 * τ + r.1 - da.2.1))
          else 0 := by
    convert Finset.sum_filter (s := Finset.range (b + 1) ×ˢ (Finset.univ : Finset (Fin τ)))
      (fun da : ℕ × Fin τ ↦ da.2.1 ≤ da.1 * τ + r.1)
      (fun da : ℕ × Fin τ ↦
        u ((b - da.1) * τ + da.2.1) x * (θ ^ da.2.1) ((G x y).coeff (da.1 * τ + r.1 - da.2.1)))
  rw [← hfilt]
  refine Finset.sum_nbij'
    (fun da ↦ (b - da.1) * τ + da.2.1)
    (fun s ↦ (b - s / τ, ⟨s % τ, Nat.mod_lt s hτ_pos⟩))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, a⟩ hda
    dsimp at hda ⊢
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hda
    rcases hda with ⟨⟨hd, _⟩, had⟩
    rw [Finset.mem_range]
    have hmul : (b - d) * τ + d * τ = b * τ := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.lt_succ_iff.mp hd)]
    calc
      (b - d) * τ + a.1 ≤ (b - d) * τ + (d * τ + r.1) := Nat.add_le_add_left had _
      _ = ((b - d) * τ + d * τ) + r.1 := (Nat.add_assoc _ _ _).symm
      _ = b * τ + r.1 := by rw [hmul]
      _ < b * τ + r.1 + 1 := Nat.lt_succ_self _
  · intro s hs
    rw [Finset.mem_range] at hs
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    have hdiv_mod : s / τ * τ + s % τ = s := Nat.div_add_mod' s τ
    have hmod_lt : s % τ < τ := Nat.mod_lt s hτ_pos
    have hq_le : s / τ ≤ b := by
      by_contra hlt
      have hge : b + 1 ≤ s / τ := Nat.lt_of_not_le hlt
      have hmul : (b + 1) * τ ≤ s / τ * τ := Nat.mul_le_mul_right τ hge
      have hsucc : (b + 1) * τ = b * τ + τ := Nat.succ_mul b τ
      have _hlt_r : r.1 < τ := r.isLt
      omega
    have hmul : (b - s / τ) * τ + s / τ * τ = b * τ := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hq_le]
    nth_rw 1 [← hdiv_mod] at hs
    rw [← hmul] at hs
    refine ⟨⟨Nat.sub_lt_succ b (s / τ), Finset.mem_univ _⟩, ?_⟩
    dsimp
    omega
  · rintro ⟨d, a⟩ hda
    dsimp at hda ⊢
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hda
    rcases hda with ⟨⟨hd, _⟩, _⟩
    have hd_le : d ≤ b := Nat.lt_succ_iff.mp hd
    have ha_lt : a.1 < τ := a.isLt
    have hdiv : ((b - d) * τ + a.1) / τ = b - d := by
      rw [add_comm ((b - d) * τ) a.1, Nat.add_mul_div_right a.1 (b - d) hτ_pos,
        Nat.div_eq_of_lt ha_lt, zero_add]
    have hmod : ((b - d) * τ + a.1) % τ = a.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ha_lt]
    ext
    · simp [hdiv, Nat.sub_sub_self hd_le]
    · simp [hmod]
  · intro s hs
    dsimp
    have hq_le : s / τ ≤ b := by
      rw [Finset.mem_range] at hs
      by_contra hlt
      have hge : b + 1 ≤ s / τ := Nat.lt_of_not_le hlt
      have hmul : (b + 1) * τ ≤ s / τ * τ := Nat.mul_le_mul_right τ hge
      have hsucc : (b + 1) * τ = b * τ + τ := Nat.succ_mul b τ
      have hdiv_mod : s / τ * τ + s % τ = s := Nat.div_add_mod' s τ
      have _hlt_r : r.1 < τ := r.isLt
      omega
    rw [Nat.sub_sub_self hq_le]
    exact Nat.div_add_mod' s τ
  · rintro ⟨d, a⟩ hda
    dsimp at hda ⊢
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hda
    rcases hda with ⟨⟨hd, _⟩, _had⟩
    have hd_le : d ≤ b := Nat.lt_succ_iff.mp hd
    have hmul : (b - d) * τ + d * τ = b * τ := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hd_le]
    have hsub_eq : b * τ + r.1 - ((b - d) * τ + a.1) = d * τ + r.1 - a.1 := by omega
    rw [hsub_eq]
    congr 1
    let j := d * τ + r.1 - a.1
    have hpow_tau : ∀ q : ℕ, (θ ^ (q * τ)) ((G x y).coeff j) = (G x y).coeff j := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        have hmul_q : (q + 1) * τ = q * τ + τ := by ring
        rw [hmul_q, pow_add]
        change (θ ^ (q * τ)) ((θ ^ τ) ((G x y).coeff j)) = (G x y).coeff j
        have hj := congrArg (fun M : Matrix (Fin k) (Fin n) F ↦ M x y) (hper j)
        simp only [mapMatrix_apply, coeffMatrix_apply] at hj
        rw [hj, ih]
    rw [add_comm ((b - d) * τ) a.1, pow_add]
    change (θ ^ a.1) ((G x y).coeff j) =
      (θ ^ a.1) ((θ ^ ((b - d) * τ)) ((G x y).coeff j))
    rw [hpow_tau (b - d)]

end Blocking

end PaperLib.SkewConvCode

/-! ### Skew trellis codes: causal right-module encoding and fixed-subfield linearity -/

namespace PaperLib.SkewTrellisCode

section TrellisEncoding

variable {F : Type*} [Ring F] {θ : F ≃+* F} {k n : ℕ}

/-- Time-domain causal encoder for a skew trellis code defined by a skew polynomial matrix
$G(D) = \sum_{i = 0}^\mu G_i D^i \in F[D; \theta]^{k \times n}$, implementing the right-module
rule $v^T(D) = G^T(D) u^T(D)$:
$$v_t = \sum_{i = 0}^{\min(t, \mu)} \theta^i(u_{t - i}) \, G_i.$$ -/
@[expose] noncomputable def skewTrellisEncode
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (u : ℕ → Fin k → F) (t : ℕ) : Fin n → F :=
  ∑ i ∈ Finset.range (min t (SkewConvCode.memory G) + 1),
    Matrix.vecMul (fun x ↦ (θ ^ i) (u (t - i) x)) (SkewConvCode.coeffMatrix G i)

/-- Definitional unfolding of `PaperLib.SkewTrellisCode.skewTrellisEncode`. -/
theorem skewTrellisEncode_def (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (u : ℕ → Fin k → F) (t : ℕ) :
    skewTrellisEncode G u t =
      ∑ i ∈ Finset.range (min t (SkewConvCode.memory G) + 1),
        Matrix.vecMul (fun x ↦ (θ ^ i) (u (t - i) x)) (SkewConvCode.coeffMatrix G i) :=
  rfl

/-- Additivity of `skewTrellisEncode` in the input sequence $u$. -/
theorem skewTrellisEncode_add (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    (u w : ℕ → Fin k → F) (t : ℕ) :
    skewTrellisEncode G (u + w) t = skewTrellisEncode G u t + skewTrellisEncode G w t := by
  ext j
  simp [skewTrellisEncode_def, Matrix.vecMul, dotProduct, add_mul, Finset.sum_add_distrib]

/-- Linearity of `skewTrellisEncode` over scalars $c \in F^\theta$ fixed by $\theta$
($\theta(c) = c$). -/
theorem skewTrellisEncode_smul_of_fix (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    {c : F} (hc : θ c = c) (u : ℕ → Fin k → F) (t : ℕ) :
    skewTrellisEncode G (fun s x ↦ c * u s x) t =
      fun j ↦ c * skewTrellisEncode G u t j := by
  have hpow : ∀ (i : ℕ), (θ ^ i) c = c := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [RingEquiv.pow_succ_apply, ih, hc]
  ext j
  simp only [skewTrellisEncode_def, Finset.sum_apply, Matrix.vecMul, dotProduct,
    SkewConvCode.coeffMatrix_apply, map_mul, hpow, Finset.mul_sum, mul_assoc]

private theorem skewTrellisEncode_eq_sum_range
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ)) (u : ℕ → Fin k → F) (t : ℕ) :
    skewTrellisEncode G u t =
      ∑ i ∈ Finset.range (t + 1),
        Matrix.vecMul (fun x ↦ (θ ^ i) (u (t - i) x)) (SkewConvCode.coeffMatrix G i) := by
  rw [skewTrellisEncode_def]
  refine Finset.sum_subset
    (Finset.range_mono (Nat.succ_le_succ (min_le_left t (SkewConvCode.memory G))))
    fun i hi hnot ↦ ?_
  have hit : i ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have himin : ¬ (i ≤ min t (SkewConvCode.memory G)) :=
    fun h ↦ hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
  have hlt : SkewConvCode.memory G < i := by omega
  rw [SkewConvCode.coeffMatrix_eq_zero_of_memory_lt hlt, Matrix.vecMul_zero]

/-- Whenever there exist $i_0 \ge 1$, $c \in F$ with $\theta^{i_0}(c) \neq c$, and matrix entry
$(G_{i_0})_{xy} \neq 0$, the skew trellis encoder `skewTrellisEncode G` fails $F$-linearity on
causal sequences (witnessed by the single-pulse input $u_0 = e_x$, $u_t = 0$ for $t > 0$). -/
theorem exists_not_linear_skewTrellisEncode [NoZeroDivisors F]
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    {i₀ : ℕ} (hi₀ : 1 ≤ i₀) {c : F} (hc : (θ ^ i₀) c ≠ c)
    {x : Fin k} {y : Fin n} (hG : SkewConvCode.coeffMatrix G i₀ x y ≠ 0) :
    ∃ u : ℕ → Fin k → F,
      (∀ t, i₀ < t → u t = 0) ∧
      skewTrellisEncode G (fun t r ↦ c * u t r) i₀ y ≠ c * skewTrellisEncode G u i₀ y := by
  classical
  let u : ℕ → Fin k → F := fun t r ↦ if t = 0 ∧ r = x then 1 else 0
  refine ⟨u, fun t ht ↦ by ext r; simp [u, show t ≠ 0 by omega], ?_⟩
  have heval : ∀ a : F,
      skewTrellisEncode G (fun t r ↦ a * u t r) i₀ y =
        (θ ^ i₀) a * SkewConvCode.coeffMatrix G i₀ x y := by
    intro a
    rw [skewTrellisEncode_eq_sum_range]
    simp only [Finset.sum_apply, Matrix.vecMul, dotProduct, SkewConvCode.coeffMatrix_apply]
    rw [Finset.sum_eq_single i₀]
    · simp only [Nat.sub_self, true_and, u]
      rw [Finset.sum_eq_single x]
      · simp
      · intro r _ hrx
        simp [hrx]
      · intro hx
        exact (hx (Finset.mem_univ x)).elim
    · intro i hi hii₀
      rw [Finset.mem_range] at hi
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hne0 : i₀ - i ≠ 0 := by omega
      simp [u, hne0]
    · intro hi₀_not
      exact (hi₀_not (Finset.mem_range.mpr (Nat.lt_succ_self i₀))).elim
  have heval1 := heval 1
  simp only [one_mul, map_one] at heval1
  rw [heval c, heval1]
  intro heq
  have hsub : ((θ ^ i₀) c - c) * SkewConvCode.coeffMatrix G i₀ x y = 0 := by
    rw [sub_mul, sub_eq_zero]
    exact heq
  rcases mul_eq_zero.mp hsub with h1 | h2
  · exact hc (sub_eq_zero.mp h1)
  · exact hG h2

end TrellisEncoding

section RationalRightEncoding

variable {F : Type*} [Field F] {θ : F ≃+* F} {k n : ℕ}

/-- Causal rational inputs $u(D) \in F(D; \theta)^k$ map to causal right-module outputs
$v^T(D) = G^T(D) u^T(D)$ under any polynomial generator matrix $G(D)$. -/
theorem isCausal_mulVec_transpose_ofPolyMatrix
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    {u : Fin k → SkewFractionField F θ} (hu : ∀ x, (u x).IsCausal) (j : Fin n) :
    (Matrix.mulVec (SkewConvCode.ofPolyMatrix G).transpose u j).IsCausal := by
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, SkewConvCode.ofPolyMatrix_apply]
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ((SkewFractionField.isCausal_ofPoly (G a j)).mul (hu a)).add ih

/-- The nonnegative-time coefficient sequence of $v^T(D) = G^T(D) u^T(D)$ for causal $u(D)$
equals `skewTrellisEncode G (fun s x ↦ (u x).seqCoeff s)`. -/
theorem seqCoeff_mulVec_transpose_ofPolyMatrix
    (G : Matrix (Fin k) (Fin n) (SkewPolynomialRing F θ))
    {u : Fin k → SkewFractionField F θ} (hu : ∀ x, (u x).IsCausal) (t : ℕ) (j : Fin n) :
    (Matrix.mulVec (SkewConvCode.ofPolyMatrix G).transpose u j).seqCoeff t =
      skewTrellisEncode G (fun s x ↦ (u x).seqCoeff s) t j := by
  rw [skewTrellisEncode_eq_sum_range]
  simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct, SkewConvCode.ofPolyMatrix_apply,
    Finset.sum_apply]
  have hsum_seq :
      ∀ (s : Finset (Fin k)) (f : Fin k → SkewFractionField F θ),
        (∑ x ∈ s, f x).seqCoeff t = ∑ x ∈ s, (f x).seqCoeff t := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, SkewFractionField.seqCoeff_add, ih, Finset.sum_insert ha]
  rw [hsum_seq]
  have hmul :
      (∑ x : Fin k, (SkewFractionField.ofPoly (G x j) * u x).seqCoeff t) =
        ∑ x : Fin k, ∑ i ∈ Finset.range (t + 1),
          (G x j).coeff i * (θ ^ i) ((u x).seqCoeff (t - i)) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    exact SkewFractionField.seqCoeff_ofPoly_mul (G x j) (hu x) t
  rw [hmul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

end RationalRightEncoding

end PaperLib.SkewTrellisCode
