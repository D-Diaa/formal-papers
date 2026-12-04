module

public import PaperLib.Analysis.HarmonicAnalysis.DyadicWalsh.Quasimeasures.Basic
public import PaperLib.Analysis.HarmonicAnalysis.DyadicWalsh.Series

/-!
# Fourier–Walsh Quasimeasure Isomorphism, Dirichlet Representation, and Shell Localization

This module develops rank-independent integration of locally constant functions against dyadic
quasimeasures, Fourier–Walsh coefficients $\widehat{\tau}_n$ and local cube integrals
$\widehat{\tau}_n(\Delta)$, the canonical $\mathbb{C}$-linear isomorphism
$\mathcal{S}(G^d) \simeq_{\mathbb{C}} \mathcal{Q}(G^d)$, and the Dirichlet-kernel and dyadic-shell
integral representations of rectangular Walsh partial sums.

## Main declarations

- `PaperLib.MeasureTheory.dyadicCubeRep`, `PaperLib.MeasureTheory.IsLocallyConstantAtRank`,
  `PaperLib.MeasureTheory.DyadicQuasimeasure.integralAtRank`,
  `PaperLib.MeasureTheory.DyadicQuasimeasure.integral`,
  `PaperLib.MeasureTheory.DyadicQuasimeasure.setIntegral`: rank-independent integration of locally
  constant functions against a dyadic quasimeasure.
- `PaperLib.MeasureTheory.DyadicQuasimeasure.coeff`,
  `PaperLib.MeasureTheory.DyadicQuasimeasure.localCoeff`,
  `PaperLib.MeasureTheory.DyadicQuasimeasure.coeff_eq_sum_localCoeff`: Fourier–Walsh coefficients,
  local cube integrals, and the partition identity.
- `PaperLib.MeasureTheory.sum_setIntegral_walshPaleyMulti_dyadicGroupCube_of_le`,
  `PaperLib.MeasureTheory.DyadicQuasimeasure.ofSeries`,
  `PaperLib.MeasureTheory.DyadicQuasimeasure.coeff_ofSeries`,
  `PaperLib.MeasureTheory.DyadicQuasimeasure.apply_dyadicGroupCube_eq_sum_coeff`,
  `PaperLib.MeasureTheory.DyadicQuasimeasure.seriesLinearEquiv`: Haar cube integrals of rectangular
  partial sums and the canonical $\mathbb{C}$-linear isomorphism $\mathcal{S}(G^d)
  \simeq_{\mathbb{C}} \mathcal{Q}(G^d)$.
- `PaperLib.MeasureTheory.DyadicQuasimeasure.walshRectPartialSum_coeff_eq_dirichlet`,
  `PaperLib.MeasureTheory.DyadicQuasimeasure.sum_shell_coeff_walshPaleyMulti_eq_localCoeff`:
  Dirichlet-kernel and dyadic-shell localization formulas.
## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.MeasureTheory

/-- Representative point of the canonical dyadic cube $\Delta(k, m)$. -/
def dyadicCubeRep (d k : ℕ) (m : Fin d → ℕ) : Fin d → DyadicGroup :=
  fun l t ↦ if t < k then dyadicDigit (m l) (k - 1 - t) else 0

/-- Definitional formula for `PaperLib.MeasureTheory.dyadicCubeRep`. -/
lemma dyadicCubeRep_def (d k : ℕ) (m : Fin d → ℕ) :
    dyadicCubeRep d k m = fun l t ↦ if t < k then dyadicDigit (m l) (k - 1 - t) else 0 := by rfl

/-- `dyadicCubeRep d k m` belongs to `dyadicGroupCube d k m`. -/
lemma dyadicCubeRep_mem (d k : ℕ) (m : Fin d → ℕ) :
    dyadicCubeRep d k m ∈ dyadicGroupCube d k m :=
  mem_dyadicGroupCube.mpr fun _ ↦ mem_dyadicGroupInterval.mpr fun t ht ↦ by
    simp [dyadicCubeRep_def, ht]

/-- $\varphi : G^d \to \mathbb{C}$ is locally constant at dyadic rank $k_0 \in \mathbb{N}$ if it is
constant on every rank-$k_0$ dyadic cube. -/
def IsLocallyConstantAtRank (d k₀ : ℕ) (φ : (Fin d → DyadicGroup) → ℂ) : Prop :=
  ∀ m : Fin d → ℕ, ∀ g₁ ∈ dyadicGroupCube d k₀ m, ∀ g₂ ∈ dyadicGroupCube d k₀ m, φ g₁ = φ g₂

lemma isLocallyConstantAtRank_def (d k₀ : ℕ) (φ : (Fin d → DyadicGroup) → ℂ) :
    IsLocallyConstantAtRank d k₀ φ =
      ∀ m : Fin d → ℕ, ∀ g₁ ∈ dyadicGroupCube d k₀ m, ∀ g₂ ∈ dyadicGroupCube d k₀ m,
        φ g₁ = φ g₂ := by rfl

@[grind =] lemma isLocallyConstantAtRank_iff {d k₀ : ℕ} {φ : (Fin d → DyadicGroup) → ℂ} :
    IsLocallyConstantAtRank d k₀ φ ↔
      ∀ m : Fin d → ℕ, ∀ g₁ ∈ dyadicGroupCube d k₀ m, ∀ g₂ ∈ dyadicGroupCube d k₀ m,
        φ g₁ = φ g₂ := Iff.rfl

/-- Upward rank monotonicity of `IsLocallyConstantAtRank`. -/
lemma IsLocallyConstantAtRank.mono {d k₀ k : ℕ} {φ : (Fin d → DyadicGroup) → ℂ}
    (hφ : IsLocallyConstantAtRank d k₀ φ) (hk : k₀ ≤ k) : IsLocallyConstantAtRank d k φ := by
  intro m g₁ hg₁ g₂ hg₂
  refine hφ (dyadicCubeIndex d k₀ g₁) g₁ (self_mem_dyadicGroupCube_dyadicCubeIndex d k₀ g₁) g₂
    (mem_dyadicGroupCube.mpr fun l ↦ mem_dyadicGroupInterval.mpr fun t ht ↦ ?_)
  rw [(mem_dyadicGroupInterval.mp (mem_dyadicGroupCube.mp hg₂ l) t (lt_of_lt_of_le ht hk)).trans
    (mem_dyadicGroupInterval.mp (mem_dyadicGroupCube.mp hg₁ l) t (lt_of_lt_of_le ht hk)).symm]
  exact mem_dyadicGroupInterval.mp
    (mem_dyadicGroupCube.mp (self_mem_dyadicGroupCube_dyadicCubeIndex d k₀ g₁) l) t ht

/-- Every Walsh–Paley character $W_n$ with $n_l < 2^k$ is locally constant at rank $k$. -/
lemma isLocallyConstantAtRank_walshPaleyMulti {d k : ℕ} {n : Fin d → ℕ} (hn : ∀ l, n l < 2 ^ k) :
    IsLocallyConstantAtRank d k (walshPaleyMulti d n) :=
  fun _ _ hg₁ _ hg₂ ↦ (walshPaleyMulti_eq_walshMatrix_of_mem hn hg₁).trans
    (walshPaleyMulti_eq_walshMatrix_of_mem hn hg₂).symm

/-- Every Walsh–Dirichlet kernel $D_N$ with $N_l \le 2^k$ is locally constant at rank $k$. -/
lemma isLocallyConstantAtRank_walshDirichlet {d k : ℕ} {N : Fin d → ℕ} (hN : ∀ l, N l ≤ 2 ^ k) :
    IsLocallyConstantAtRank d k (walshDirichlet d N) :=
  fun _ _ hg₁ _ hg₂ ↦ walshDirichlet_eq_of_mem hN hg₁ hg₂

/-- Left translation `(g + ·)` preserves `IsLocallyConstantAtRank d k`. -/
lemma IsLocallyConstantAtRank.comp_add_left {d k : ℕ} {φ : (Fin d → DyadicGroup) → ℂ}
    (hφ : IsLocallyConstantAtRank d k φ) (g : Fin d → DyadicGroup) :
    IsLocallyConstantAtRank d k (fun h ↦ φ (g + h)) := fun m h₁ hh₁ h₂ hh₂ ↦ by
  refine hφ (fun l ↦ dyadicXorIndex k (g l) (m l)) _ ?_ _ ?_ <;>
    rw [← image_add_left_dyadicGroupCube]
  · exact ⟨h₁, hh₁, rfl⟩
  · exact ⟨h₂, hh₂, rfl⟩

namespace DyadicQuasimeasure

/-- Rank-$k$ quasimeasure sum $\sum_{m < 2^k \mathbf{1}} \varphi(\Delta(k, m)) \tau(\Delta(k, m))$.
-/
def integralAtRank {d : ℕ} (τ : DyadicQuasimeasure d) (k : ℕ)
    (φ : (Fin d → DyadicGroup) → ℂ) : ℂ :=
  ∑ m ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ k)),
    φ (dyadicCubeRep d k m) * τ (dyadicGroupCube d k m)

lemma integralAtRank_def {d : ℕ} (τ : DyadicQuasimeasure d) (k : ℕ)
    (φ : (Fin d → DyadicGroup) → ℂ) :
    τ.integralAtRank k φ =
      ∑ m ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ k)),
        φ (dyadicCubeRep d k m) * τ (dyadicGroupCube d k m) := by rfl

/-- Evaluating `integralAtRank` with any chosen point $x_m \in \Delta(k, m)$ per rank-$k$ cube. -/
theorem integralAtRank_eq_sum_of_mem {d k : ℕ} (τ : DyadicQuasimeasure d)
    {φ : (Fin d → DyadicGroup) → ℂ} (hφ : IsLocallyConstantAtRank d k φ)
    (x : (Fin d → ℕ) → (Fin d → DyadicGroup))
    (hx : ∀ m, (∀ l, m l < 2 ^ k) → x m ∈ dyadicGroupCube d k m) :
    τ.integralAtRank k φ =
      ∑ m ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ k)),
        φ (x m) * τ (dyadicGroupCube d k m) :=
  Finset.sum_congr rfl fun m hm ↦ by
    rw [hφ m _ (dyadicCubeRep_mem d k m) _
      (hx m fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hm l))]

/-- **Rank Independence of Quasimeasure Integration**: if $\varphi$ is locally constant at rank
$k_0$, then `τ.integralAtRank k φ = τ.integralAtRank k₀ φ` for all $k \ge k_0$. -/
theorem integralAtRank_eq_of_le {d k₀ k : ℕ} (τ : DyadicQuasimeasure d)
    {φ : (Fin d → DyadicGroup) → ℂ} (hφ : IsLocallyConstantAtRank d k₀ φ) (hk : k₀ ≤ k) :
    τ.integralAtRank k φ = τ.integralAtRank k₀ φ := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction s with
  | zero => simp
  | succ s ih =>
    have hφs : IsLocallyConstantAtRank d (k₀ + s) φ := hφ.mono (Nat.le_add_right k₀ s)
    rw [← ih (Nat.le_add_right k₀ s), ← add_assoc, integralAtRank_def τ (k₀ + s) φ]
    have hstep : ∀ m ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ (k₀ + s))),
        φ (dyadicCubeRep d (k₀ + s) m) * τ (dyadicGroupCube d (k₀ + s) m) =
          ∑ σ : Fin d → Fin 2,
            φ (dyadicCubeRep d (k₀ + s + 1) (fun l ↦ 2 * m l + (σ l).1)) *
              τ (dyadicGroupCube d (k₀ + s + 1) (fun l ↦ 2 * m l + (σ l).1)) := fun m hm ↦ by
      have hm_lt : ∀ l, m l < 2 ^ (k₀ + s) :=
        fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hm l)
      rw [τ.apply_dyadicGroupCube_eq_sum_succ hm_lt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hsub : dyadicGroupCube d (k₀ + s + 1) (fun l ↦ 2 * m l + (σ l).1) ⊆
          dyadicGroupCube d (k₀ + s) m := by
        simpa [add_assoc] using
          dyadicGroupCube_subcube_subset (s := 1) hm_lt (fun l ↦ by simpa using (σ l).2)
      rw [hφs m _ (dyadicCubeRep_mem _ _ _) _ (hsub (dyadicCubeRep_mem _ _ _))]
    rw [Finset.sum_congr rfl hstep, integralAtRank_def]
    exact (sum_piFinset_two_mul_add fun q ↦
      φ (dyadicCubeRep d (k₀ + s + 1) q) * τ (dyadicGroupCube d (k₀ + s + 1) q)).symm

/-- Rank-independent integral $\int_{G^d} \varphi(h)\,d\tau(h)$ of a locally constant function
$\varphi : G^d \to \mathbb{C}$, returning $0$ if $\varphi$ is not locally constant at any rank. -/
noncomputable def integral {d : ℕ} (τ : DyadicQuasimeasure d)
    (φ : (Fin d → DyadicGroup) → ℂ) : ℂ := by
  classical
  exact if h : ∃ k₀ : ℕ, IsLocallyConstantAtRank d k₀ φ then τ.integralAtRank h.choose φ else 0

/-- Evaluation of `τ.integral φ` at any valid constancy rank $k_0$. -/
theorem integral_eq_integralAtRank {d k₀ : ℕ} (τ : DyadicQuasimeasure d)
    {φ : (Fin d → DyadicGroup) → ℂ} (hφ : IsLocallyConstantAtRank d k₀ φ) :
    τ.integral φ = τ.integralAtRank k₀ φ := by
  classical
  have hex : ∃ k : ℕ, IsLocallyConstantAtRank d k φ := ⟨k₀, hφ⟩
  simp only [integral, hex, ↓reduceDIte]
  rw [← τ.integralAtRank_eq_of_le hex.choose_spec (le_max_left hex.choose k₀),
    ← τ.integralAtRank_eq_of_le hφ (le_max_right hex.choose k₀)]

/-- Local quasimeasure integral $\int_E \varphi(h)\,d\tau(h) :=
\int_{G^d} \mathbf{1}_E(h) \varphi(h)\,d\tau(h)$ over $E \subseteq G^d$. -/
noncomputable def setIntegral {d : ℕ} (τ : DyadicQuasimeasure d)
    (E : Set (Fin d → DyadicGroup)) (φ : (Fin d → DyadicGroup) → ℂ) : ℂ := by
  classical exact τ.integral (E.indicator φ)

@[simp, grind =]
lemma setIntegral_empty {d : ℕ} (τ : DyadicQuasimeasure d) (φ : (Fin d → DyadicGroup) → ℂ) :
    τ.setIntegral ∅ φ = 0 := by
  classical
  rw [setIntegral, τ.integral_eq_integralAtRank (k₀ := 0) (fun _ _ _ _ _ ↦ by simp),
    integralAtRank_def]
  simp

private lemma isLocallyConstantAtRank_indicator_cube {d k₀ r : ℕ} {m₀ : Fin d → ℕ}
    (hm₀ : ∀ l, m₀ l < 2 ^ r) {φ : (Fin d → DyadicGroup) → ℂ}
    (hφ : IsLocallyConstantAtRank d k₀ φ) {k : ℕ} (hk₀ : k₀ ≤ k) (hr : r ≤ k) :
    IsLocallyConstantAtRank d k ((dyadicGroupCube d r m₀).indicator φ) := by
  classical
  intro m g₁ hg₁ g₂ hg₂
  let m' := dyadicCubeIndex d k g₁
  have hg₁' : g₁ ∈ dyadicGroupCube d k m' := self_mem_dyadicGroupCube_dyadicCubeIndex d k g₁
  have hg₂' : g₂ ∈ dyadicGroupCube d k m' :=
    mem_dyadicGroupCube.mpr fun l ↦ mem_dyadicGroupInterval.mpr fun t ht ↦
      (mem_dyadicGroupInterval.mp (mem_dyadicGroupCube.mp hg₂ l) t ht).trans
        ((mem_dyadicGroupInterval.mp (mem_dyadicGroupCube.mp hg₁ l) t ht).symm.trans
          (mem_dyadicGroupInterval.mp (mem_dyadicGroupCube.mp hg₁' l) t ht))
  rcases dyadicGroupCube_subset_or_disjoint_of_le hr hm₀ (dyadicCubeIndex_lt d k g₁) with hs | hd
  · rw [Set.indicator_of_mem (hs hg₁'), Set.indicator_of_mem (hs hg₂')]
    exact (hφ.mono hk₀) m g₁ hg₁ g₂ hg₂
  · rw [Set.indicator_of_notMem fun h ↦ hd.le_bot ⟨hg₁', h⟩,
      Set.indicator_of_notMem fun h ↦ hd.le_bot ⟨hg₂', h⟩]

/-- Evaluation of `τ.setIntegral (dyadicGroupCube d r m₀) φ` at any rank $k \ge \max(k_0, r)$. -/
theorem setIntegral_dyadicGroupCube_eq_sum {d k₀ r k : ℕ} (τ : DyadicQuasimeasure d)
    {m₀ : Fin d → ℕ} (hm₀ : ∀ l, m₀ l < 2 ^ r) {φ : (Fin d → DyadicGroup) → ℂ}
    (hφ : IsLocallyConstantAtRank d k₀ φ) (hk₀ : k₀ ≤ k) (hr : r ≤ k) :
    τ.setIntegral (dyadicGroupCube d r m₀) φ =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (2 ^ k)).filter
          (fun m ↦ dyadicGroupCube d k m ⊆ dyadicGroupCube d r m₀),
        φ (dyadicCubeRep d k m) * τ (dyadicGroupCube d k m) := by
  classical
  rw [setIntegral,
    τ.integral_eq_integralAtRank (isLocallyConstantAtRank_indicator_cube hm₀ hφ hk₀ hr),
    integralAtRank_def]
  trans ∑ m ∈ @Finset.filter _ _
      (fun m ↦ Classical.propDecidable (dyadicGroupCube d k m ⊆ dyadicGroupCube d r m₀))
      (Fintype.piFinset fun _ : Fin d ↦ Finset.range (2 ^ k)),
      φ (dyadicCubeRep d k m) * τ (dyadicGroupCube d k m)
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rcases dyadicGroupCube_subset_or_disjoint_of_le hr hm₀
      (fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hm l)) with hsub | hdisj
    · simp [hsub, Set.indicator_of_mem (hsub (dyadicCubeRep_mem d k m))]
    · simp [show ¬ dyadicGroupCube d k m ⊆ dyadicGroupCube d r m₀ from fun hs ↦
          hdisj.le_bot ⟨dyadicCubeRep_mem d k m, hs (dyadicCubeRep_mem d k m)⟩,
        Set.indicator_of_notMem fun h ↦ hdisj.le_bot ⟨dyadicCubeRep_mem d k m, h⟩]
  · rw [Finset.filter_congr_decidable]

/-- Minimum binary rank $\max_l (\lfloor \log_2 n_l \rfloor + 1)$ with $n_l < 2^{\mathrm{rank}}$. -/
def walshCoeffRank {d : ℕ} (n : Fin d → ℕ) : ℕ :=
  Finset.univ.sup fun l : Fin d ↦ Nat.log 2 (n l) + 1

lemma lt_two_pow_walshCoeffRank {d : ℕ} (n : Fin d → ℕ) (l : Fin d) :
    n l < 2 ^ walshCoeffRank n :=
  (Nat.lt_pow_succ_log_self one_lt_two (n l)).trans_le <| Nat.pow_le_pow_right two_pos <|
    Finset.le_sup (f := fun l' : Fin d ↦ Nat.log 2 (n l') + 1) (Finset.mem_univ l)

/-- The $n$-th **Fourier–Walsh coefficient** $\widehat{\tau}_n = \int_{G^d} W_n(h)\,d\tau(h)$ of
`τ : DyadicQuasimeasure d`. -/
noncomputable def coeff {d : ℕ} (τ : DyadicQuasimeasure d) (n : Fin d → ℕ) : ℂ :=
  τ.integral (walshPaleyMulti d n)

lemma coeff_def {d : ℕ} (τ : DyadicQuasimeasure d) (n : Fin d → ℕ) :
    τ.coeff n = τ.integral (walshPaleyMulti d n) := by rfl

/-- **Rank-Independent Matrix Formula for `τ.coeff n`**: for any rank $k$ with $n_l < 2^k$,
$\widehat{\tau}_n = \sum_{m < 2^k \mathbf{1}} W_{n, m}^{(k)} \tau(\Delta(k, m))$. -/
theorem coeff_eq_sum_of_lt {d k : ℕ} (τ : DyadicQuasimeasure d) {n : Fin d → ℕ}
    (hn : ∀ l, n l < 2 ^ k) :
    τ.coeff n =
      ∑ m ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ k)),
        walshMatrix d k n m * τ (dyadicGroupCube d k m) := by
  rw [coeff_def, τ.integral_eq_integralAtRank (isLocallyConstantAtRank_walshPaleyMulti hn),
    integralAtRank_def]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [walshPaleyMulti_eq_walshMatrix_of_mem hn (dyadicCubeRep_mem d k m)]

@[simp, grind =] lemma zero_coeff {d : ℕ} (n : Fin d → ℕ) :
    (0 : DyadicQuasimeasure d).coeff n = 0 := by
  rw [(0 : DyadicQuasimeasure d).coeff_eq_sum_of_lt (lt_two_pow_walshCoeffRank n)]; simp

@[simp, grind =] lemma add_coeff {d : ℕ} (τ₁ τ₂ : DyadicQuasimeasure d) (n : Fin d → ℕ) :
    (τ₁ + τ₂).coeff n = τ₁.coeff n + τ₂.coeff n := by
  have hn := lt_two_pow_walshCoeffRank n
  rw [(τ₁ + τ₂).coeff_eq_sum_of_lt hn, τ₁.coeff_eq_sum_of_lt hn, τ₂.coeff_eq_sum_of_lt hn,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_add]

@[simp, grind =] lemma smul_coeff {d : ℕ} (c : ℂ) (τ : DyadicQuasimeasure d) (n : Fin d → ℕ) :
    (c • τ).coeff n = c * τ.coeff n := by
  have hn := lt_two_pow_walshCoeffRank n
  rw [(c • τ).coeff_eq_sum_of_lt hn, τ.coeff_eq_sum_of_lt hn, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_left_comm]

/-- The **local Fourier–Walsh integral** $\widehat{\tau}_n(\Delta) = \int_\Delta W_n(h)\,d\tau(h)$.
-/
noncomputable def localCoeff {d : ℕ} (τ : DyadicQuasimeasure d) (n : Fin d → ℕ)
    (Δ : Set (Fin d → DyadicGroup)) : ℂ := τ.setIntegral Δ (walshPaleyMulti d n)

lemma localCoeff_def {d : ℕ} (τ : DyadicQuasimeasure d) (n : Fin d → ℕ)
    (Δ : Set (Fin d → DyadicGroup)) :
    τ.localCoeff n Δ = τ.setIntegral Δ (walshPaleyMulti d n) := by rfl

@[simp, grind =] lemma localCoeff_empty {d : ℕ} (τ : DyadicQuasimeasure d) (n : Fin d → ℕ) :
    τ.localCoeff n ∅ = 0 := τ.setIntegral_empty _

/-- **Rank-Independent Formula for `τ.localCoeff`**: for $m_{0,l} < 2^r$, $r \le k$, $n_l < 2^k$,
$\widehat{\tau}_n(\Delta(r, m_0)) = \sum_{\Delta(k, m) \subseteq \Delta(r, m_0)}
W_{n, m}^{(k)} \tau(\Delta(k, m))$. -/
theorem localCoeff_dyadicGroupCube_eq_sum {d r k : ℕ} (τ : DyadicQuasimeasure d)
    {n m₀ : Fin d → ℕ} (hm₀ : ∀ l, m₀ l < 2 ^ r) (hr : r ≤ k) (hn : ∀ l, n l < 2 ^ k) :
    τ.localCoeff n (dyadicGroupCube d r m₀) =
      ∑ m ∈ (Fintype.piFinset fun _ : Fin d ↦ Finset.range (2 ^ k)).filter
          (fun m ↦ dyadicGroupCube d k m ⊆ dyadicGroupCube d r m₀),
        walshMatrix d k n m * τ (dyadicGroupCube d k m) := by
  rw [localCoeff_def, τ.setIntegral_dyadicGroupCube_eq_sum hm₀
    (isLocallyConstantAtRank_walshPaleyMulti hn) le_rfl hr]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [walshPaleyMulti_eq_walshMatrix_of_mem hn (dyadicCubeRep_mem d k m)]

/-- When $n_l < 2^r$, $\widehat{\tau}_n(\Delta(r, m_0)) = W_{n, m_0}^{(r)} \tau(\Delta(r, m_0))$. -/
theorem localCoeff_dyadicGroupCube_of_lt {d r : ℕ} (τ : DyadicQuasimeasure d)
    {n m₀ : Fin d → ℕ} (hm₀ : ∀ l, m₀ l < 2 ^ r) (hn : ∀ l, n l < 2 ^ r) :
    τ.localCoeff n (dyadicGroupCube d r m₀) =
      walshMatrix d r n m₀ * τ (dyadicGroupCube d r m₀) := by
  rw [τ.localCoeff_dyadicGroupCube_eq_sum hm₀ le_rfl hn]
  have hsing : (Fintype.piFinset fun _ : Fin d ↦ Finset.range (2 ^ r)).filter
      (fun m ↦ dyadicGroupCube d r m ⊆ dyadicGroupCube d r m₀) = {m₀} := by
    ext m
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Finset.mem_singleton]
    refine ⟨fun ⟨hm_lt, hsub⟩ ↦ by_contra fun hne ↦
      (disjoint_dyadicGroupCube_of_ne hm_lt hm₀ hne).le_bot
        ⟨dyadicCubeRep_mem d r m, hsub (dyadicCubeRep_mem d r m)⟩, ?_⟩
    rintro rfl
    exact ⟨hm₀, subset_rfl⟩
  rw [hsing, Finset.sum_singleton]

/-- **Partition Identity for Local Fourier–Walsh Integrals**:
$\widehat{\tau}_n = \sum_{q < 2^r \mathbf{1}} \widehat{\tau}_n(\Delta(r, q))$. -/
theorem coeff_eq_sum_localCoeff {d : ℕ} (τ : DyadicQuasimeasure d) (n : Fin d → ℕ) (r : ℕ) :
    τ.coeff n =
      ∑ q ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ r)),
        τ.localCoeff n (dyadicGroupCube d r q) := by
  classical
  let k := max r (walshCoeffRank n)
  have hrk : r ≤ k := le_max_left _ _
  have hn_lt : ∀ l, n l < 2 ^ k := fun l ↦
    (lt_two_pow_walshCoeffRank n l).trans_le (Nat.pow_le_pow_right two_pos (le_max_right _ _))
  let U := Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ k))
  let R := Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ r))
  rw [Finset.sum_congr rfl fun q hq ↦ τ.localCoeff_dyadicGroupCube_eq_sum
    (fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hq l)) hrk hn_lt]
  have hdisj : PairwiseDisjoint (R : Set (Fin d → ℕ))
      (fun q ↦ U.filter (fun m ↦ dyadicGroupCube d k m ⊆ dyadicGroupCube d r q)) :=
    fun q₁ hq₁ q₂ hq₂ hne ↦ Finset.disjoint_left.mpr fun m hm₁ hm₂ ↦
      (disjoint_dyadicGroupCube_of_ne
        (fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hq₁ l))
        (fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hq₂ l)) hne).le_bot
        ⟨(Finset.mem_filter.mp hm₁).2 (dyadicCubeRep_mem d k m),
          (Finset.mem_filter.mp hm₂).2 (dyadicCubeRep_mem d k m)⟩
  have hbiUnion : R.biUnion
      (fun q ↦ U.filter (fun m ↦ dyadicGroupCube d k m ⊆ dyadicGroupCube d r q)) = U := by
    ext m; simp only [Finset.mem_biUnion, Finset.mem_filter]
    refine ⟨fun ⟨_, _, hmU, _⟩ ↦ hmU, fun hmU ↦ ?_⟩
    have hm_lt : ∀ l, m l < 2 ^ k := fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hmU l)
    have hq_lt : ∀ l, m l / 2 ^ (k - r) < 2 ^ r := fun l ↦ by
      have hm_l := hm_lt l
      rw [show 2 ^ k = 2 ^ (k - r) * 2 ^ r by rw [← pow_add, Nat.sub_add_cancel hrk]] at hm_l
      exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by simpa [mul_comm] using hm_l)
    exact ⟨fun l ↦ m l / 2 ^ (k - r),
      Fintype.mem_piFinset.mpr fun l ↦ Finset.mem_range.mpr (hq_lt l), hmU,
      (dyadicGroupCube_subset_iff hrk hq_lt hm_lt).mpr fun _ ↦ rfl⟩
  rw [← Finset.sum_biUnion hdisj, hbiUnion, τ.coeff_eq_sum_of_lt hn_lt]

end DyadicQuasimeasure

/-- **Haar Integral Formula for Rectangular Walsh Partial Sums on Dyadic Cubes**: for $2^k \le M_l$,
$\sum_{n < M} \int_{\Delta(k, m)} a_n W_n(g)\,d\mu(g) =
\sum_{n < 2^k \mathbf{1}} \int_{\Delta(k, m)} a_n W_n(g)\,d\mu(g) =
2^{-kd} S_{2^k}(a)(\Delta(k, m))$. -/
theorem sum_setIntegral_walshPaleyMulti_dyadicGroupCube_of_le {d k : ℕ}
    (a : (Fin d → ℕ) → ℂ) (m : Fin d → ℕ) {M : Fin d → ℕ} (hM : ∀ l, 2 ^ k ≤ M l) :
    ∑ n ∈ Fintype.piFinset (fun l : Fin d ↦ Finset.range (M l)),
        (∫ g in dyadicGroupCube d k m, a n * walshPaleyMulti d n g ∂dyadicGroupHaar d) =
      ((2 : ℂ) ^ (k * d))⁻¹ * walshCubicPartialSum d a (2 ^ k) (dyadicCubeRep d k m) ∧
    ∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ k)),
        (∫ g in dyadicGroupCube d k m, a n * walshPaleyMulti d n g ∂dyadicGroupHaar d) =
      ((2 : ℂ) ^ (k * d))⁻¹ * walshCubicPartialSum d a (2 ^ k) (dyadicCubeRep d k m) := by
  have hsmall : ∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ k)),
      (∫ g in dyadicGroupCube d k m, a n * walshPaleyMulti d n g ∂dyadicGroupHaar d) =
      ((2 : ℂ) ^ (k * d))⁻¹ * walshCubicPartialSum d a (2 ^ k) (dyadicCubeRep d k m) := by
    rw [walshCubicPartialSum_def,
      walshRectPartialSum_eq_sum_walshMatrix_of_mem (fun _ ↦ le_rfl) (dyadicCubeRep_mem d k m),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [integral_const_mul, setIntegral_walshPaleyMulti_dyadicGroupCube_of_lt
      (fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hn l))]; ring
  refine ⟨?_, hsmall⟩
  rw [← hsmall]
  refine (Finset.sum_subset (Fintype.piFinset_subset _ _ fun l ↦ Finset.range_mono (hM l))
    fun n _ hnot ↦ ?_).symm
  rw [Fintype.mem_piFinset] at hnot; push Not at hnot; obtain ⟨l₀, hl₀⟩ := hnot
  rw [integral_const_mul, setIntegral_walshPaleyMulti_dyadicGroupCube_of_exists_le m
    ⟨l₀, not_lt.mp (mt Finset.mem_range.mpr hl₀)⟩, mul_zero]

private lemma seriesCubeVal_child_sum {d : ℕ} (a : (Fin d → ℕ) → ℂ)
    (k : ℕ) (m : Fin d → ℕ) (hm : ∀ l, m l < 2 ^ k) :
    ((2 : ℂ) ^ (k * d))⁻¹ * walshCubicPartialSum d a (2 ^ k) (dyadicCubeRep d k m) =
      ∑ σ : Fin d → Fin 2, ((2 : ℂ) ^ ((k + 1) * d))⁻¹ * walshCubicPartialSum d a (2 ^ (k + 1))
        (dyadicCubeRep d (k + 1) (fun l ↦ 2 * m l + (σ l).1)) := by
  have h1 := (sum_setIntegral_walshPaleyMulti_dyadicGroupCube_of_le a m
    fun _ ↦ Nat.pow_le_pow_right two_pos (Nat.le_succ k)).1
  have h2 : ∀ σ : Fin d → Fin 2,
      ((2 : ℂ) ^ ((k + 1) * d))⁻¹ * walshCubicPartialSum d a (2 ^ (k + 1))
        (dyadicCubeRep d (k + 1) (fun l ↦ 2 * m l + (σ l).1)) =
      ∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ (k + 1))),
        ∫ g in dyadicGroupCube d (k + 1) (fun l ↦ 2 * m l + (σ l).1),
          a n * walshPaleyMulti d n g ∂dyadicGroupHaar d := fun σ ↦
    (sum_setIntegral_walshPaleyMulti_dyadicGroupCube_of_le a _ fun _ : Fin d ↦ le_rfl).2.symm
  rw [← h1, Finset.sum_congr rfl fun σ _ ↦ h2 σ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [dyadicGroupCube_eq_iUnion_succ hm,
    integral_iUnion_fintype (fun _ ↦ measurableSet_dyadicGroupCube d (k + 1) _)
      (pairwise_disjoint_dyadicGroupCube_succ hm)
      (fun _ ↦ ((integrable_walshPaleyMulti d n).const_mul (a n)).integrableOn)]

namespace DyadicQuasimeasure

/-- The dyadic quasimeasure $\Phi(a) \in \mathcal{Q}(G^d)$ associated to a formal multiple Walsh
series $a : (\mathrm{Fin}\,d \to \mathbb{N}) \to \mathbb{C}$ ($d \ge 1$), defined on canonical
rank-$k$ cubes by $\Phi(a)(\Delta(k, m)) = 2^{-kd} S_{2^k}(a)(\Delta(k, m))$. -/
noncomputable def ofSeries {d : ℕ} [NeZero d] (a : (Fin d → ℕ) → ℂ) :
    DyadicQuasimeasure d :=
  ofCubeValues
    (fun k m ↦ ((2 : ℂ) ^ (k * d))⁻¹ * walshCubicPartialSum d a (2 ^ k) (dyadicCubeRep d k m))
    (seriesCubeVal_child_sum a)

theorem ofSeries_dyadicGroupCube {d k : ℕ} [NeZero d] (a : (Fin d → ℕ) → ℂ)
    {m : Fin d → ℕ} (hm : ∀ l, m l < 2 ^ k) {g : Fin d → DyadicGroup}
    (hg : g ∈ dyadicGroupCube d k m) :
    ofSeries a (dyadicGroupCube d k m) =
      ((2 : ℂ) ^ (k * d))⁻¹ * walshCubicPartialSum d a (2 ^ k) g := by
  rw [ofSeries, ofCubeValues_dyadicGroupCube _ _ hm,
    walshCubicPartialSum_eq_of_mem le_rfl (dyadicCubeRep_mem d k m) hg]

@[simp, grind =]
theorem ofSeries_dyadicGroupCube_eq_sum {d k : ℕ} [NeZero d] (a : (Fin d → ℕ) → ℂ)
    {m : Fin d → ℕ} (hm : ∀ l, m l < 2 ^ k) :
    ofSeries a (dyadicGroupCube d k m) =
      ((2 : ℂ) ^ (k * d))⁻¹ *
        ∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ k)),
          a n * walshMatrix d k n m := by
  rw [ofSeries_dyadicGroupCube a hm (dyadicCubeRep_mem d k m), walshCubicPartialSum_def,
    walshRectPartialSum_eq_sum_walshMatrix_of_mem (fun _ ↦ le_rfl) (dyadicCubeRep_mem d k m)]

/-- **Forward Inversion ($\Psi \circ \Phi = \mathrm{id}$)**: `(ofSeries a).coeff n = a n`. -/
@[simp, grind =]
theorem coeff_ofSeries {d : ℕ} [NeZero d] (a : (Fin d → ℕ) → ℂ) (n : Fin d → ℕ) :
    (ofSeries a).coeff n = a n := by
  let k := walshCoeffRank n
  have hn : ∀ l, n l < 2 ^ k := lt_two_pow_walshCoeffRank n
  let U := Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ k))
  rw [(ofSeries a).coeff_eq_sum_of_lt hn]
  have hterm : ∀ m ∈ U, walshMatrix d k n m * ofSeries a (dyadicGroupCube d k m) =
      ((2 : ℂ) ^ (k * d))⁻¹ * ∑ p ∈ U, a p * (walshMatrix d k n m * walshMatrix d k p m) :=
    fun m hm ↦ by
      rw [ofSeries_dyadicGroupCube_eq_sum a
        (fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hm l)),
        ← mul_assoc, mul_comm (walshMatrix d k n m), mul_assoc, Finset.mul_sum]
      exact congrArg (((2 : ℂ) ^ (k * d))⁻¹ * ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
  have hortho : ∀ p ∈ U, ∑ m ∈ U, a p * (walshMatrix d k n m * walshMatrix d k p m) =
      if n = p then a p * (2 : ℂ) ^ (k * d) else 0 := fun p hp ↦ by
    rw [← Finset.mul_sum, sum_walshMatrix_mul hn
      (fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hp l))]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hortho, Finset.sum_eq_single n
    (fun _ _ hne ↦ by simp [Ne.symm hne])
    (fun hnot ↦ (hnot (Fintype.mem_piFinset.mpr fun l ↦ Finset.mem_range.mpr (hn l))).elim)]
  simp only [↓reduceIte]
  rw [mul_comm, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), mul_one]

/-- **Reverse Inversion ($\Phi \circ \Psi = \mathrm{id}$)**:
$\tau(\Delta(k, m)) = 2^{-kd} \sum_{n < 2^k \mathbf{1}} \widehat{\tau}_n W_{n, m}^{(k)} =
\int_{\Delta(k, m)} \sum_{n < 2^k \mathbf{1}} \widehat{\tau}_n W_n(g)\,d\mu(g)$. -/
theorem apply_dyadicGroupCube_eq_sum_coeff {d k : ℕ} (τ : DyadicQuasimeasure d)
    {m : Fin d → ℕ} (hm : ∀ l, m l < 2 ^ k) :
    τ (dyadicGroupCube d k m) =
      ((2 : ℂ) ^ (k * d))⁻¹ *
        ∑ n ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ k)),
          τ.coeff n * walshMatrix d k n m ∧
    τ (dyadicGroupCube d k m) =
      ∫ g in dyadicGroupCube d k m,
        walshCubicPartialSum d τ.coeff (2 ^ k) g ∂dyadicGroupHaar d := by
  let U := Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ k))
  have hfirst : ((2 : ℂ) ^ (k * d))⁻¹ * ∑ n ∈ U, τ.coeff n * walshMatrix d k n m =
      τ (dyadicGroupCube d k m) := by
    have hexp : ∀ n ∈ U, τ.coeff n * walshMatrix d k n m =
        ∑ q ∈ U, τ (dyadicGroupCube d k q) * (walshMatrix d k q n * walshMatrix d k m n) :=
      fun n hn ↦ by
        rw [τ.coeff_eq_sum_of_lt (fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hn l)),
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun q _ ↦ by
          rw [walshMatrix_comm d k n q, walshMatrix_comm d k n m]; ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    have hortho : ∀ q ∈ U, ∑ n ∈ U, τ (dyadicGroupCube d k q) *
        (walshMatrix d k q n * walshMatrix d k m n) =
        if q = m then τ (dyadicGroupCube d k q) * (2 : ℂ) ^ (k * d) else 0 := fun q hq ↦ by
      rw [← Finset.mul_sum, sum_walshMatrix_mul
        (fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hq l)) hm]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hortho, Finset.sum_eq_single m (fun _ _ hne ↦ by simp [hne])
      (fun hnot ↦ (hnot (Fintype.mem_piFinset.mpr fun l ↦ Finset.mem_range.mpr (hm l))).elim)]
    simp only [↓reduceIte]
    rw [mul_comm, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), mul_one]
  refine ⟨hfirst.symm, ?_⟩
  rw [setIntegral_congr_fun (measurableSet_dyadicGroupCube d k m) (fun g hg ↦ by
      rw [walshCubicPartialSum_def,
        walshRectPartialSum_eq_sum_walshMatrix_of_mem (fun _ ↦ le_rfl) hg]),
    setIntegral_const, dyadicGroupHaar_real_dyadicGroupCube, Complex.real_smul]
  push_cast; exact hfirst.symm

/-- Pointwise evaluation of $S_{2^k}(\widehat{\tau})(g)$ on $\Delta(k, m)$:
$S_{2^k}(\widehat{\tau})(g) = 2^{kd} \tau(\Delta(k, m))$ for all $g \in \Delta(k, m)$. -/
theorem walshCubicPartialSum_coeff_two_pow {d k : ℕ} (τ : DyadicQuasimeasure d)
    {m : Fin d → ℕ} (hm : ∀ l, m l < 2 ^ k) {g : Fin d → DyadicGroup}
    (hg : g ∈ dyadicGroupCube d k m) :
    walshCubicPartialSum d τ.coeff (2 ^ k) g = (2 : ℂ) ^ (k * d) * τ (dyadicGroupCube d k m) := by
  rw [(τ.apply_dyadicGroupCube_eq_sum_coeff hm).1, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul, walshCubicPartialSum_def,
    walshRectPartialSum_eq_sum_walshMatrix_of_mem (fun _ ↦ le_rfl) hg]

@[simp, grind =]
theorem ofSeries_coeff {d : ℕ} [NeZero d] (τ : DyadicQuasimeasure d) :
    ofSeries τ.coeff = τ :=
  ext_dyadicGroupCube fun _ _ hm ↦ by
    rw [ofSeries_dyadicGroupCube_eq_sum _ hm, (τ.apply_dyadicGroupCube_eq_sum_coeff hm).1]

/-- **Canonical $\mathbb{C}$-Linear Equivalence $\mathcal{S}(G^d) \simeq_{\mathbb{C}}
\mathcal{Q}(G^d)$** (`ofSeries` / `coeff`). -/
noncomputable def seriesLinearEquiv (d : ℕ) [NeZero d] :
    ((Fin d → ℕ) → ℂ) ≃ₗ[ℂ] DyadicQuasimeasure d where
  toFun := ofSeries
  map_add' _ _ := ext_dyadicGroupCube fun _ _ hm ↦ by
    simp [ofSeries_dyadicGroupCube_eq_sum _ hm, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' _ _ := ext_dyadicGroupCube fun _ _ hm ↦ by
    simp [ofSeries_dyadicGroupCube_eq_sum _ hm, mul_assoc, ← Finset.mul_sum, mul_left_comm]
  invFun := coeff
  left_inv a := funext (coeff_ofSeries a)
  right_inv := ofSeries_coeff

@[simp, grind =] lemma seriesLinearEquiv_apply {d : ℕ} [NeZero d] (a : (Fin d → ℕ) → ℂ) :
    seriesLinearEquiv d a = ofSeries a := by rfl

@[simp, grind =] lemma seriesLinearEquiv_symm_apply {d : ℕ} [NeZero d] (τ : DyadicQuasimeasure d) :
    (seriesLinearEquiv d).symm τ = τ.coeff := by rfl

theorem exists_coeff_ne_zero_of_ne_zero {d : ℕ} [NeZero d] {τ : DyadicQuasimeasure d}
    (hτ : τ ≠ 0) : ∃ n, τ.coeff n ≠ 0 := by
  by_contra hall; push Not at hall
  have hc0 : τ.coeff = 0 := funext hall
  apply hτ
  rw [← τ.ofSeries_coeff, hc0]
  exact (seriesLinearEquiv d).map_zero

/-- **Dirichlet-Kernel Integral Representation of Rectangular Partial Sums**: for $N_l \le 2^k$,
$S_N(\widehat{\tau})(g) = \int_{G^d} D_N(g + h)\,d\tau(h)
= \sum_{m < 2^k \mathbf{1}} \tau(\Delta(k, m)) D_N(g + \Delta(k, m))
= \sum_{m < 2^k \mathbf{1}} \tau(g + \Delta(k, m)) D_N(\Delta(k, m))$. -/
theorem walshRectPartialSum_coeff_eq_dirichlet {d k : ℕ} (τ : DyadicQuasimeasure d)
    {N : Fin d → ℕ} (hN : ∀ l, N l ≤ 2 ^ k) (g : Fin d → DyadicGroup) :
    walshRectPartialSum d τ.coeff N g = τ.integral (fun h ↦ walshDirichlet d N (g + h)) ∧
    walshRectPartialSum d τ.coeff N g =
      ∑ m ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ k)),
        τ (dyadicGroupCube d k m) * walshDirichlet d N (g + dyadicCubeRep d k m) ∧
    walshRectPartialSum d τ.coeff N g =
      ∑ m ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ k)),
        τ ((g + ·) '' dyadicGroupCube d k m) * walshDirichlet d N (dyadicCubeRep d k m) := by
  let U := Fintype.piFinset (fun _ : Fin d ↦ Finset.range (2 ^ k))
  have hsum1 : walshRectPartialSum d τ.coeff N g =
      ∑ m ∈ U, τ (dyadicGroupCube d k m) * walshDirichlet d N (g + dyadicCubeRep d k m) := by
    rw [walshRectPartialSum_def, rectPartialSum_def]
    have hterm : ∀ n ∈ Fintype.piFinset (fun l : Fin d ↦ Finset.range (N l)),
        τ.coeff n * walshPaleyMulti d n g =
          ∑ m ∈ U, τ (dyadicGroupCube d k m) * walshPaleyMulti d n (g + dyadicCubeRep d k m) :=
      fun n hn ↦ by
        have hn_lt : ∀ l, n l < 2 ^ k := fun l ↦
          (Finset.mem_range.mp (Fintype.mem_piFinset.mp hn l)).trans_le (hN l)
        rw [τ.coeff_eq_sum_of_lt hn_lt, Finset.sum_mul]
        exact Finset.sum_congr rfl fun m _ ↦ by
          rw [walshPaleyMulti_add,
            walshPaleyMulti_eq_walshMatrix_of_mem hn_lt (dyadicCubeRep_mem d k m)]
          ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, ← walshDirichlet_def]
  have hint : τ.integral (fun h ↦ walshDirichlet d N (g + h)) =
      ∑ m ∈ U, τ (dyadicGroupCube d k m) * walshDirichlet d N (g + dyadicCubeRep d k m) := by
    rw [τ.integral_eq_integralAtRank ((isLocallyConstantAtRank_walshDirichlet hN).comp_add_left g),
      integralAtRank_def]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hsum2 : (∑ m ∈ U, τ (dyadicGroupCube d k m) * walshDirichlet d N (g + dyadicCubeRep d k m)) =
      ∑ m' ∈ U, τ ((g + ·) '' dyadicGroupCube d k m') * walshDirichlet d N (dyadicCubeRep d k m') :=
    Finset.sum_bij (fun m _ ↦ fun l ↦ dyadicXorIndex k (g l) (m l))
      (fun m _ ↦ Fintype.mem_piFinset.mpr fun l ↦
        Finset.mem_range.mpr (dyadicXorIndex_lt k (g l) (m l)))
      (fun m₁ hm₁ m₂ hm₂ heq ↦ funext fun l ↦ by
        have h1 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hm₁ l)
        have h2 := Finset.mem_range.mp (Fintype.mem_piFinset.mp hm₂ l)
        rw [← dyadicXorIndex_involutive h1 (g l), congr_fun heq l,
          dyadicXorIndex_involutive h2 (g l)])
      (fun m' hm' ↦ ⟨fun l ↦ dyadicXorIndex k (g l) (m' l),
        Fintype.mem_piFinset.mpr fun l ↦ Finset.mem_range.mpr (dyadicXorIndex_lt k (g l) (m' l)),
        funext fun l ↦ dyadicXorIndex_involutive
          (Finset.mem_range.mp (Fintype.mem_piFinset.mp hm' l)) (g l)⟩)
      fun m hm ↦ by
        have hm_lt : ∀ l, m l < 2 ^ k := fun l ↦ Finset.mem_range.mp (Fintype.mem_piFinset.mp hm l)
        have himg : (g + ·) '' dyadicGroupCube d k (fun l ↦ dyadicXorIndex k (g l) (m l)) =
            dyadicGroupCube d k m := by
          rw [image_add_left_dyadicGroupCube]
          exact congrArg (dyadicGroupCube d k)
            (funext fun l ↦ dyadicXorIndex_involutive (hm_lt l) (g l))
        have hmem_shift : g + dyadicCubeRep d k m ∈
            dyadicGroupCube d k (fun l ↦ dyadicXorIndex k (g l) (m l)) := by
          rw [← image_add_left_dyadicGroupCube]; exact ⟨_, dyadicCubeRep_mem d k m, rfl⟩
        rw [himg, walshDirichlet_eq_of_mem hN hmem_shift (dyadicCubeRep_mem d k _)]
  exact ⟨hsum1.trans hint.symm, hsum1, hsum1.trans hsum2⟩

/-- **Dyadic Shell Localization Formula**: for $2^q \mid N_l$ and
$\Delta := \Delta(q, \mathrm{dyadicCubeIndex}\,d\,q\,g)$,
$\sum_{N \le n < N + 2^q \mathbf{1}} \widehat{\tau}_n W_n(g)
= \int_{G^d} \prod_{l < d} (D_{N_l + 2^q}(g_l + h_l) - D_{N_l}(g_l + h_l))\,d\tau(h)
= 2^{qd} W_N(g) \widehat{\tau}_N(\Delta)$. -/
theorem sum_shell_coeff_walshPaleyMulti_eq_localCoeff {d q : ℕ} (τ : DyadicQuasimeasure d)
    (g : Fin d → DyadicGroup) {N : Fin d → ℕ} (hdvd : ∀ l, 2 ^ q ∣ N l) :
    let Δ := dyadicGroupCube d q (dyadicCubeIndex d q g)
    ∑ n ∈ Fintype.piFinset (fun l : Fin d ↦ Finset.Ico (N l) (N l + 2 ^ q)),
        τ.coeff n * walshPaleyMulti d n g =
      τ.integral (fun h ↦ ∏ l : Fin d,
        (walshDirichlet1D (N l + 2 ^ q) (g l + h l) - walshDirichlet1D (N l) (g l + h l))) ∧
    τ.integral (fun h ↦ ∏ l : Fin d,
        (walshDirichlet1D (N l + 2 ^ q) (g l + h l) - walshDirichlet1D (N l) (g l + h l))) =
      (2 : ℂ) ^ (q * d) * walshPaleyMulti d N g * τ.localCoeff N Δ := by
  classical
  intro Δ
  let S := Fintype.piFinset (fun l : Fin d ↦ Finset.Ico (N l) (N l + 2 ^ q))
  let K : (Fin d → DyadicGroup) → ℂ := fun h ↦ ∏ l : Fin d,
    (walshDirichlet1D (N l + 2 ^ q) (g l + h l) - walshDirichlet1D (N l) (g l + h l))
  have hK_sum : ∀ h, K h = ∑ n ∈ S, walshPaleyMulti d n g * walshPaleyMulti d n h := fun h ↦ by
    have h1d : ∀ l : Fin d, walshDirichlet1D (N l + 2 ^ q) (g l + h l) -
        walshDirichlet1D (N l) (g l + h l) =
        ∑ m ∈ Finset.Ico (N l) (N l + 2 ^ q), walshPaley1D m (g l) * walshPaley1D m (h l) :=
      fun l ↦ by
        rw [walshDirichlet1D_def, walshDirichlet1D_def,
          ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right (N l) (2 ^ q)), add_sub_cancel_left]
        exact Finset.sum_congr rfl fun m _ ↦ walshPaley1D_add m (g l) (h l)
    dsimp only [K]; simp_rw [h1d]; rw [Finset.prod_univ_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.prod_mul_distrib, ← walshPaleyMulti_def, ← walshPaleyMulti_def]
  have hmem_iff : ∀ h : Fin d → DyadicGroup,
      (∀ l : Fin d, g l + h l ∈ dyadicGroupInterval q 0) ↔ h ∈ Δ := fun h ↦ by
    have hmem0 : (∀ l : Fin d, g l + h l ∈ dyadicGroupInterval q 0) ↔
        g + h ∈ dyadicGroupCube d q 0 := by
      rw [mem_dyadicGroupCube]; rfl
    rw [hmem0]
    have hidx : (fun l ↦ dyadicXorIndex q (g l) ((0 : Fin d → ℕ) l)) = dyadicCubeIndex d q g :=
      funext fun l ↦ by
        rw [Pi.zero_apply, dyadicXorIndex_eq_dyadicPrefixIndex_add
          (by simp : (0 : DyadicGroup) ∈ dyadicGroupInterval q 0) (g l), add_zero,
          dyadicCubeIndex_apply]
    rw [← mem_preimage, preimage_add_left_dyadicGroupCube d q g 0, hidx]
  have hK_ind : K = Δ.indicator
      (fun h ↦ (2 : ℂ) ^ (q * d) * walshPaleyMulti d N g * walshPaleyMulti d N h) :=
    funext fun h ↦ by
      dsimp only [K]; simp_rw [fun l ↦ walshDirichlet1D_add_two_pow_sub (hdvd l) (g l + h l)]
      by_cases hh : h ∈ Δ
      · have hall := (hmem_iff h).mpr hh
        simp_rw [fun l ↦ show (if g l + h l ∈ dyadicGroupInterval q 0 then
            (2 : ℂ) ^ q * walshPaley1D (N l) (g l + h l) else 0) =
            (2 : ℂ) ^ q * (walshPaley1D (N l) (g l) * walshPaley1D (N l) (h l)) by
          rw [ite_eq_left_iff.mpr fun hc ↦ (hc (hall l)).elim, walshPaley1D_add]]
        rw [Set.indicator_of_mem hh, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← walshPaleyMulti_def,
          ← walshPaleyMulti_def, mul_assoc]
      · obtain ⟨l₀, hl₀⟩ := not_forall.mp (mt (hmem_iff h).mp hh)
        rw [Set.indicator_of_notMem hh]
        exact Finset.prod_eq_zero (Finset.mem_univ l₀)
          (ite_eq_right_iff.mpr fun hc ↦ (hl₀ hc).elim)
  let k := max q (walshCoeffRank fun l ↦ N l + 2 ^ q)
  have hqk : q ≤ k := le_max_left _ _
  have htop_lt : ∀ l, N l + 2 ^ q < 2 ^ k := fun l ↦
    (lt_two_pow_walshCoeffRank (fun l' ↦ N l' + 2 ^ q) l).trans_le
      (Nat.pow_le_pow_right two_pos (le_max_right _ _))
  have hN_lt : ∀ l, N l < 2 ^ k := fun l ↦
    (Nat.lt_add_of_pos_right (by positivity)).trans (htop_lt l)
  have hK_loc : IsLocallyConstantAtRank d k K := by
    rw [hK_ind]
    refine isLocallyConstantAtRank_indicator_cube (dyadicCubeIndex_lt d q g) ?_ le_rfl hqk
    intro m h₁ hh₁ h₂ hh₂; dsimp only
    rw [(isLocallyConstantAtRank_walshPaleyMulti hN_lt) m h₁ hh₁ h₂ hh₂]
  refine ⟨?_, ?_⟩
  · rw [τ.integral_eq_integralAtRank hK_loc, integralAtRank_def]
    simp_rw [hK_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_lt : ∀ l, n l < 2 ^ k := fun l ↦
      ((Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hn l)).2).trans (htop_lt l)
    rw [τ.coeff_eq_sum_of_lt hn_lt, Finset.sum_mul]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [walshPaleyMulti_eq_walshMatrix_of_mem hn_lt (dyadicCubeRep_mem d k m)]; ring
  · have hloc_N := isLocallyConstantAtRank_indicator_cube (dyadicCubeIndex_lt d q g)
      (isLocallyConstantAtRank_walshPaleyMulti hN_lt) le_rfl hqk
    rw [τ.integral_eq_integralAtRank hK_loc, localCoeff_def, setIntegral,
      τ.integral_eq_integralAtRank hloc_N, integralAtRank_def, integralAtRank_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hK_ind]
    by_cases hmΔ : dyadicCubeRep d k m ∈ Δ
    · rw [Set.indicator_of_mem hmΔ, Set.indicator_of_mem hmΔ]; ring
    · rw [Set.indicator_of_notMem hmΔ, Set.indicator_of_notMem hmΔ]; ring

end DyadicQuasimeasure

end PaperLib.MeasureTheory
