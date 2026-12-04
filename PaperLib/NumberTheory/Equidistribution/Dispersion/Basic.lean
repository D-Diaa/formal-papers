module

public import PaperLib.NumberTheory.BracketingCover.Basic

/-!
# Dispersion on the Cube and the Torus: Foundations

Foundational theory of empty-box dispersion $\mathrm{disp}(P)$ and $\widetilde{\mathrm{disp}}(P)$,
minimal dispersion $\mathrm{disp}^*(n, d)$ and $\widetilde{\mathrm{disp}}^*(n, d)$, inverse minimal
dispersion $N(\varepsilon, d)$ and $\widetilde{N}(\varepsilon, d)$, finite $\delta$-approximation
nets, and benchmark / dimension-barrier theorems on the $d$-dimensional unit cube $[0, 1]^d$.

## Main definitions

* `torusInterval`, `torusBox`, `torusBoxes`: periodic 1D torus intervals $I(u, v)$,
  $d$-dimensional torus boxes $\widetilde{B}(a, b)$, and the torus box family
  $\widetilde{\mathcal{R}}_d$.
* `largeBoxes`, `torusLargeBoxes`: large-volume subfamilies $\mathcal{B}_d(\varepsilon)$ and
  $\widetilde{\mathcal{B}}_d(\varepsilon)$.
* `dispersion`, `torusDispersion`: cube and torus dispersion functionals of a point set.
* `minDispersion`, `torusMinDispersion`: minimal cube and torus dispersion over $n$-element
  subsets of $[0, 1]^d$.
* `invMinDispersion`, `torusInvMinDispersion`: inverse minimal cube and torus dispersion.
* `IsDeltaApprox`, `IsTorusDeltaApprox`: finite $\delta$-approximation nets for
  $\mathcal{B}_d(\varepsilon)$ and $\widetilde{\mathcal{B}}_d(\varepsilon)$.

## Main results

* `exists_subset_mem_unanchoredBoxes_volume_eq`, `exists_subset_mem_torusBoxes_volume_eq`:
  continuous downward volume shrinking inside $\mathcal{R}_d$ and $\widetilde{\mathcal{R}}_d$.
* `dispersion_le_iff_nonempty_inter`, `torusDispersion_le_iff_nonempty_inter`: piercing
  characterizations of cube and torus dispersion.
* `exists_minDispersion_le_of_pos`, `exists_torusMinDispersion_le_of_pos`,
  `invMinDispersion_le_iff`, `torusInvMinDispersion_le_iff`: uniform-grid finiteness for all
  $\varepsilon > 0$ and Galois-type duality between minimal dispersion and inverse minimal
  dispersion.
* `dispersion_le_of_isDeltaApprox`, `torusDispersion_le_of_isTorusDeltaApprox`: piercing
  reduction via finite $\delta$-approximations.
* `dispersion_singleton_half`, `minDispersion_one`, `invMinDispersion_eq_one_of_half_le`,
  `two_le_invMinDispersion_of_lt_half`: exact single-point cube benchmark
  $\mathrm{disp}^*(1, d) = 1/2$.
* `torusMinDispersion_eq_one_of_lt`, `le_torusInvMinDispersion_of_lt_one`: torus dimension
  barrier $\widetilde{\mathrm{disp}}^*(n, d) = 1$ for $n < d$ and
  $\widetilde{N}(\varepsilon, d) \ge d$ for $\varepsilon \in (0, 1)$.

## References

* H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, CBMS-NSF Regional
  Conference Series in Applied Mathematics 63, SIAM, Philadelphia, PA, 1992.
* G. Rote and R. F. Tichy, *Quasi-Monte-Carlo methods and the dispersion of point sequences*,
  Math. Comput. Modelling 23 (1996), no. 8–9, 9–23.
* J. Dick and F. Pillichshammer, *Digital Nets and Sequences*, Cambridge University Press,
  Cambridge, 2010.
* C. Aistleitner, A. Hinrichs, and D. Rudolf, *On the size of the largest empty box amidst a
  point set*, Discrete Appl. Math. 230 (2017), 146–150.
* M. Ullrich and J. Vybíral, *An upper bound on the minimal dispersion*, J. Complexity 45 (2018),
  120–126.
* J. Sosnovec, *A note on minimal dispersion of point sets in the unit cube*, European J. Combin.
  69 (2018), 255–259.
-/

public section

open MeasureTheory NumberTheory Set
open scoped BigOperators ENNReal

namespace PaperLib.NumberTheory.Dispersion

/-! ### 1. Torus Intervals, Torus Boxes, Large-Volume Families, and Volume Shrinking -/

section TorusBoxes

/-- For $d \ge 1$, every box in `BracketingCover.unanchoredBoxes d` admits an ordered corner
representation $a \le b$ in $[0, 1]^d$. -/
theorem mem_unanchoredBoxes_iff_le {d : ℕ} {B : Set (Fin d → ℝ)} (hd : 1 ≤ d) :
    B ∈ BracketingCover.unanchoredBoxes d ↔
      ∃ a ∈ BracketingCover.closedUnitCube d, ∃ b ∈ BracketingCover.closedUnitCube d,
        a ≤ b ∧ B = Discrepancy.axisBox a b := by
  refine ⟨fun hB ↦ ?_, fun ⟨a, ha, b, hb, _, hB⟩ ↦
    BracketingCover.mem_unanchoredBoxes_iff.mpr ⟨a, ha, b, hb, hB⟩⟩
  rcases BracketingCover.mem_unanchoredBoxes_iff.mp hB with ⟨x, hx, y, hy, rfl⟩
  by_cases hlt : ∀ i, x i < y i
  · exact ⟨x, hx, y, hy, fun i ↦ (hlt i).le, rfl⟩
  · push Not at hlt
    have hemp1 : Discrepancy.axisBox x y = ∅ := BracketingCover.axisBox_eq_empty_iff.mpr hlt
    have hemp0 : Discrepancy.axisBox (0 : Fin d → ℝ) 0 = ∅ :=
      BracketingCover.axisBox_eq_empty_iff.mpr ⟨⟨0, hd⟩, le_rfl⟩
    exact ⟨0, BracketingCover.zero_mem_closedUnitCube d,
      0, BracketingCover.zero_mem_closedUnitCube d, le_rfl, hemp1.trans hemp0.symm⟩

/-- Periodic 1D torus interval $I(u, v) \subseteq \mathbb{R}$: $(u, v)$ if $u < v$,
$[0, 1] \setminus [v, u]$ if $v < u$, and $\emptyset$ if $u = v$. -/
noncomputable def torusInterval (u v : ℝ) : Set ℝ :=
  if u < v then Set.Ioo u v else if v < u then Set.Icc 0 1 \ Set.Icc v u else ∅

theorem torusInterval_def (u v : ℝ) :
    torusInterval u v =
      if u < v then Set.Ioo u v else if v < u then Set.Icc 0 1 \ Set.Icc v u else ∅ := by
  rfl

@[simp, grind =]
theorem mem_torusInterval_iff {u v z : ℝ} :
    z ∈ torusInterval u v ↔
      if u < v then z ∈ Set.Ioo u v
      else if v < u then z ∈ Set.Icc (0 : ℝ) 1 \ Set.Icc v u else False := by
  rw [torusInterval_def]; split_ifs <;> simp

/-- When $u < v$, `torusInterval u v` is the open interval $(u, v)$. -/
theorem torusInterval_of_lt {u v : ℝ} (h : u < v) : torusInterval u v = Set.Ioo u v := by
  simp [torusInterval_def, h]

/-- When $v < u$, `torusInterval u v` is the wrap-around complement $[0, 1] \setminus [v, u]$. -/
theorem torusInterval_of_gt {u v : ℝ} (h : v < u) :
    torusInterval u v = Set.Icc 0 1 \ Set.Icc v u := by
  simp [torusInterval_def, h, h.not_gt]

@[simp, grind =]
theorem torusInterval_self (u : ℝ) : torusInterval u u = ∅ := by
  simp [torusInterval_def]

@[measurability]
theorem measurableSet_torusInterval (u v : ℝ) : MeasurableSet (torusInterval u v) := by
  rw [torusInterval_def]
  split_ifs
  · exact measurableSet_Ioo
  · exact measurableSet_Icc.diff measurableSet_Icc
  · exact MeasurableSet.empty

/-- Every periodic torus interval with endpoints in $[0, 1]$ lies inside $[0, 1]$. -/
theorem torusInterval_subset_Icc {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    torusInterval u v ⊆ Set.Icc 0 1 := by
  rw [torusInterval_def]
  split_ifs
  · exact Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc hu.1 hv.2)
  · exact Set.sdiff_subset
  · exact Set.empty_subset _

/-- `ENNReal`-valued Lebesgue measure of `torusInterval u v` for $u, v \in [0, 1]$. -/
theorem volume_torusInterval {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    volume (torusInterval u v) =
      ENNReal.ofReal (if u < v then v - u else if v < u then 1 - (u - v) else 0) := by
  rw [torusInterval_def]
  split_ifs with huv hvu
  · exact Real.volume_Ioo
  · have hsub : Set.Icc v u ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc hv.1 hu.2
    have hfin : volume (Set.Icc v u) ≠ ⊤ := by simp [Real.volume_Icc]
    rw [measure_sdiff hsub measurableSet_Icc.nullMeasurableSet hfin, Real.volume_Icc,
      Real.volume_Icc, sub_zero, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hvu.le)]
  · simp

/-- Real-valued Lebesgue measure of `torusInterval u v` for $u, v \in [0, 1]$. -/
theorem volume_real_torusInterval {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    volume.real (torusInterval u v) =
      if u < v then v - u else if v < u then 1 - (u - v) else 0 := by
  rw [measureReal_def, volume_torusInterval hu hv, ENNReal.toReal_ofReal]
  split_ifs <;> linarith [hu.1, hu.2, hv.1, hv.2]

/-- Real-valued Lebesgue measure of `torusInterval u v` is nonnegative. -/
theorem volume_real_torusInterval_nonneg (u v : ℝ) : 0 ≤ volume.real (torusInterval u v) :=
  measureReal_nonneg

/-- Real-valued Lebesgue measure of `torusInterval u v` is at most $1$ for $u, v \in [0, 1]$. -/
theorem volume_real_torusInterval_le_one {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    volume.real (torusInterval u v) ≤ 1 := by
  rw [volume_real_torusInterval hu hv]
  split_ifs <;> linarith [hu.1, hu.2, hv.1, hv.2]

/-- The $d$-dimensional periodic torus box $\widetilde{B}(a, b) = \prod_{i=1}^d I(a_i, b_i)$. -/
noncomputable def torusBox {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun i ↦ torusInterval (a i) (b i)

theorem torusBox_def {d : ℕ} (a b : Fin d → ℝ) :
    torusBox a b = Set.pi Set.univ fun i ↦ torusInterval (a i) (b i) := by
  rfl

@[grind =]
theorem mem_torusBox_iff {d : ℕ} {a b z : Fin d → ℝ} :
    z ∈ torusBox a b ↔ ∀ i, z i ∈ torusInterval (a i) (b i) := by
  simp [torusBox_def]

@[measurability]
theorem measurableSet_torusBox {d : ℕ} (a b : Fin d → ℝ) : MeasurableSet (torusBox a b) :=
  MeasurableSet.univ_pi fun i ↦ measurableSet_torusInterval (a i) (b i)

/-- Every torus box with corners in $[0, 1]^d$ is contained in $[0, 1]^d$. -/
theorem torusBox_subset_closedUnitCube {d : ℕ} {a b : Fin d → ℝ}
    (ha : a ∈ BracketingCover.closedUnitCube d) (hb : b ∈ BracketingCover.closedUnitCube d) :
    torusBox a b ⊆ BracketingCover.closedUnitCube d := fun _ hz ↦
  BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦
    torusInterval_subset_Icc (BracketingCover.mem_closedUnitCube_iff.mp ha i)
      (BracketingCover.mem_closedUnitCube_iff.mp hb i) (mem_torusBox_iff.mp hz i)

/-- Real-valued Lebesgue volume of `torusBox a b` for $a, b \in [0, 1]^d$. -/
theorem volume_real_torusBox {d : ℕ} {a b : Fin d → ℝ}
    (ha : a ∈ BracketingCover.closedUnitCube d) (hb : b ∈ BracketingCover.closedUnitCube d) :
    volume.real (torusBox a b) =
      ∏ i : Fin d, if a i < b i then b i - a i else if b i < a i then 1 - (a i - b i) else 0 := by
  rw [measureReal_def, torusBox_def, volume_pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def, volume_real_torusInterval
    (BracketingCover.mem_closedUnitCube_iff.mp ha i)
    (BracketingCover.mem_closedUnitCube_iff.mp hb i)]

/-- Real-valued Lebesgue volume of `torusBox a b` is at most $1$ for $a, b \in [0, 1]^d$. -/
theorem volume_real_torusBox_le_one {d : ℕ} {a b : Fin d → ℝ}
    (ha : a ∈ BracketingCover.closedUnitCube d) (hb : b ∈ BracketingCover.closedUnitCube d) :
    volume.real (torusBox a b) ≤ 1 :=
  BracketingCover.volume_real_le_one_of_subset_closedUnitCube (torusBox_subset_closedUnitCube ha hb)

/-- For $d \ge 1$, the torus box $\widetilde{B}(\mathbf{1}, \mathbf{0})$ is empty. -/
theorem torusBox_one_zero {d : ℕ} (hd : 1 ≤ d) : torusBox (1 : Fin d → ℝ) 0 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
  have h0 := mem_torusBox_iff.mp hz ⟨0, hd⟩
  have h10 : torusInterval (1 : ℝ) 0 = ∅ := by
    rw [torusInterval_of_gt zero_lt_one, Set.sdiff_self]
  simp [h10] at h0

/-- The torus box $\widetilde{B}(\mathbf{0}, \mathbf{1})$ equals the open cube $(0, 1)^d$. -/
theorem torusBox_zero_one (d : ℕ) :
    torusBox (0 : Fin d → ℝ) 1 = Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1 := by
  ext z
  simp [mem_torusBox_iff, torusInterval_of_lt zero_lt_one]

@[simp, grind =]
theorem volume_real_torusBox_zero_one (d : ℕ) :
    volume.real (torusBox (0 : Fin d → ℝ) 1) = 1 := by
  rw [volume_real_torusBox (BracketingCover.zero_mem_closedUnitCube d)
    (BracketingCover.one_mem_closedUnitCube d)]
  simp

/-- The family $\widetilde{\mathcal{R}}_d = \{\widetilde{B}(a, b) : a, b \in [0, 1]^d\}$ of
$d$-dimensional periodic torus boxes. -/
def torusBoxes (d : ℕ) : Set (Set (Fin d → ℝ)) :=
  {B | ∃ a ∈ BracketingCover.closedUnitCube d, ∃ b ∈ BracketingCover.closedUnitCube d,
    B = torusBox a b}

theorem torusBoxes_def (d : ℕ) :
    torusBoxes d = {B | ∃ a ∈ BracketingCover.closedUnitCube d,
      ∃ b ∈ BracketingCover.closedUnitCube d, B = torusBox a b} := by
  rfl

@[grind =]
theorem mem_torusBoxes_iff {d : ℕ} {B : Set (Fin d → ℝ)} :
    B ∈ torusBoxes d ↔ ∃ a ∈ BracketingCover.closedUnitCube d,
      ∃ b ∈ BracketingCover.closedUnitCube d, B = torusBox a b := by
  rfl

/-- Equivalence of `torusBoxes d` with the strict-endpoint parameterization $a_i \neq b_i$ for all
$i \in \mathrm{Fin}\,d$. -/
theorem mem_torusBoxes_iff_ne {d : ℕ} {B : Set (Fin d → ℝ)} :
    B ∈ torusBoxes d ↔ ∃ a ∈ BracketingCover.closedUnitCube d,
      ∃ b ∈ BracketingCover.closedUnitCube d, (∀ i, a i ≠ b i) ∧ B = torusBox a b := by
  refine ⟨fun hB ↦ ?_, fun ⟨a, ha, b, hb, _, hB⟩ ↦ ⟨a, ha, b, hb, hB⟩⟩
  rcases mem_torusBoxes_iff.mp hB with ⟨x, hx, y, hy, rfl⟩
  by_cases hne : ∀ i, x i ≠ y i
  · exact ⟨x, hx, y, hy, hne, rfl⟩
  · push Not at hne
    rcases hne with ⟨i₀, hi₀⟩
    have hd : 1 ≤ d := Nat.succ_le_of_lt i₀.pos
    have hemp : torusBox x y = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
      have hz₀ := mem_torusBox_iff.mp hz i₀
      rw [hi₀, torusInterval_self] at hz₀
      exact hz₀
    exact ⟨1, BracketingCover.one_mem_closedUnitCube d,
      0, BracketingCover.zero_mem_closedUnitCube d, fun _ ↦ one_ne_zero,
      hemp.trans (torusBox_one_zero hd).symm⟩

/-- For $d \ge 1$, the empty set belongs to `torusBoxes d`. -/
theorem empty_mem_torusBoxes {d : ℕ} (hd : 1 ≤ d) : (∅ : Set (Fin d → ℝ)) ∈ torusBoxes d :=
  ⟨1, BracketingCover.one_mem_closedUnitCube d, 0, BracketingCover.zero_mem_closedUnitCube d,
    (torusBox_one_zero hd).symm⟩

/-- For every $d \in \mathbb{N}$, `torusBoxes d` is nonempty. -/
theorem torusBoxes_nonempty (d : ℕ) : (torusBoxes d).Nonempty :=
  ⟨torusBox 0 1, 0, BracketingCover.zero_mem_closedUnitCube d,
    1, BracketingCover.one_mem_closedUnitCube d, rfl⟩

/-- Every torus box in `torusBoxes d` is a subset of $[0, 1]^d$. -/
theorem subset_closedUnitCube_of_mem_torusBoxes {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB : B ∈ torusBoxes d) : B ⊆ BracketingCover.closedUnitCube d := by
  rcases hB with ⟨a, ha, b, hb, rfl⟩
  exact torusBox_subset_closedUnitCube ha hb

/-- Every torus box in `torusBoxes d` is Borel measurable. -/
theorem measurableSet_of_mem_torusBoxes {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB : B ∈ torusBoxes d) : MeasurableSet B := by
  rcases hB with ⟨a, _, b, _, rfl⟩
  exact measurableSet_torusBox a b

/-- Every torus box in `torusBoxes d` has real-valued Lebesgue volume at most $1$. -/
theorem volume_real_le_one_of_mem_torusBoxes {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB : B ∈ torusBoxes d) : volume.real B ≤ 1 :=
  BracketingCover.volume_real_le_one_of_subset_closedUnitCube
    (subset_closedUnitCube_of_mem_torusBoxes hB)

/-- The subfamily $\mathcal{B}_d(\varepsilon) = \{B \in \mathcal{R}_d : \lambda^d(B) \ge
\varepsilon\}$ of axis-parallel cube boxes of volume at least $\varepsilon$. -/
def largeBoxes (d : ℕ) (ε : ℝ) : Set (Set (Fin d → ℝ)) :=
  {B ∈ BracketingCover.unanchoredBoxes d | ε ≤ volume.real B}

theorem largeBoxes_def (d : ℕ) (ε : ℝ) :
    largeBoxes d ε = {B ∈ BracketingCover.unanchoredBoxes d | ε ≤ volume.real B} := by
  rfl

@[simp, grind =]
theorem mem_largeBoxes_iff {d : ℕ} {ε : ℝ} {B : Set (Fin d → ℝ)} :
    B ∈ largeBoxes d ε ↔ B ∈ BracketingCover.unanchoredBoxes d ∧ ε ≤ volume.real B := by
  rfl

/-- The subfamily $\widetilde{\mathcal{B}}_d(\varepsilon) = \{B \in \widetilde{\mathcal{R}}_d :
\lambda^d(B) \ge \varepsilon\}$ of periodic torus boxes of volume at least $\varepsilon$. -/
def torusLargeBoxes (d : ℕ) (ε : ℝ) : Set (Set (Fin d → ℝ)) :=
  {B ∈ torusBoxes d | ε ≤ volume.real B}

theorem torusLargeBoxes_def (d : ℕ) (ε : ℝ) :
    torusLargeBoxes d ε = {B ∈ torusBoxes d | ε ≤ volume.real B} := by
  rfl

@[simp, grind =]
theorem mem_torusLargeBoxes_iff {d : ℕ} {ε : ℝ} {B : Set (Fin d → ℝ)} :
    B ∈ torusLargeBoxes d ε ↔ B ∈ torusBoxes d ∧ ε ≤ volume.real B := by
  rfl

/-- Whenever $\varepsilon \le 1$, `largeBoxes d ε` is nonempty (witnessed by $[0, 1)^d$). -/
theorem largeBoxes_nonempty {d : ℕ} {ε : ℝ} (hε : ε ≤ 1) : (largeBoxes d ε).Nonempty := by
  refine ⟨BracketingCover.anchoredBox 1, ?_⟩
  rw [mem_largeBoxes_iff]
  refine ⟨BracketingCover.anchoredBoxes_subset_unanchoredBoxes d
    ⟨1, BracketingCover.one_mem_closedUnitCube d, rfl⟩, ?_⟩
  rw [BracketingCover.volume_real_anchoredBox
    (BracketingCover.mem_closedUnitCube_iff_le.mp (BracketingCover.one_mem_closedUnitCube d)).1,
    BracketingCover.cornerVolume_one]
  exact hε

/-- Whenever $\varepsilon \le 1$, `torusLargeBoxes d ε` is nonempty (witnessed by $(0, 1)^d$). -/
theorem torusLargeBoxes_nonempty {d : ℕ} {ε : ℝ} (hε : ε ≤ 1) :
    (torusLargeBoxes d ε).Nonempty := by
  refine ⟨torusBox 0 1, mem_torusLargeBoxes_iff.mpr ⟨⟨0, BracketingCover.zero_mem_closedUnitCube d,
    1, BracketingCover.one_mem_closedUnitCube d, rfl⟩, ?_⟩⟩
  rwa [volume_real_torusBox_zero_one]

private lemma empty_mem_unanchoredBoxes {d : ℕ} (hd : 1 ≤ d) :
    (∅ : Set (Fin d → ℝ)) ∈ BracketingCover.unanchoredBoxes d := by
  refine ⟨0, BracketingCover.zero_mem_closedUnitCube d,
    0, BracketingCover.zero_mem_closedUnitCube d, ?_⟩
  exact (BracketingCover.axisBox_eq_empty_iff.mpr ⟨⟨0, hd⟩, le_rfl⟩).symm

private lemma rpow_inv_natCast_pow {x : ℝ} {d : ℕ} (hx : 0 ≤ x) (hd : 1 ≤ d) :
    (x ^ (1 / (d : ℝ))) ^ d = x := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hd)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hd_ne, Real.rpow_one]

/-- Continuous downward volume shrinking on the cube: for $d \ge 1$ and $\varepsilon \ge 0$, every
box $B \in \mathcal{B}_d(\varepsilon)$ contains a sub-box $B' \in \mathcal{R}_d$ of exact volume
$\varepsilon$. -/
theorem exists_subset_mem_unanchoredBoxes_volume_eq {d : ℕ} {ε : ℝ} {B : Set (Fin d → ℝ)}
    (hd : 1 ≤ d) (hε : 0 ≤ ε) (hB : B ∈ largeBoxes d ε) :
    ∃ B' ∈ BracketingCover.unanchoredBoxes d, B' ⊆ B ∧ volume.real B' = ε := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · exact ⟨∅, empty_mem_unanchoredBoxes hd, Set.empty_subset B, measureReal_empty⟩
  rcases mem_largeBoxes_iff.mp hB with ⟨hB_mem, hε_le⟩
  rcases BracketingCover.mem_unanchoredBoxes_iff.mp hB_mem with ⟨a, ha, b, hb, rfl⟩
  have hvol_pos : 0 < volume.real (Discrepancy.axisBox a b) := hε_pos.trans_le hε_le
  have hab : ∀ i, a i < b i := by
    intro i
    by_contra hle
    push Not at hle
    have hemp : Discrepancy.axisBox a b = ∅ := BracketingCover.axisBox_eq_empty_iff.mpr ⟨i, hle⟩
    simp [hemp] at hvol_pos
  set q := ε / volume.real (Discrepancy.axisBox a b)
  have hq_pos : 0 < q := div_pos hε_pos hvol_pos
  have hq_le : q ≤ 1 := (div_le_one hvol_pos).mpr hε_le
  set ρ := q ^ (1 / (d : ℝ))
  have hρ_nonneg : 0 ≤ ρ := Real.rpow_nonneg hq_pos.le _
  have hρ_le : ρ ≤ 1 := Real.rpow_le_one hq_pos.le hq_le (by positivity)
  let b' : Fin d → ℝ := fun i ↦ a i + ρ * (b i - a i)
  have hab' : a ≤ b' := fun i ↦
    le_add_of_nonneg_right (mul_nonneg hρ_nonneg (sub_nonneg.mpr (hab i).le))
  have hb'b : b' ≤ b := fun i ↦ by
    have hmul : ρ * (b i - a i) ≤ 1 * (b i - a i) :=
      mul_le_mul_of_nonneg_right hρ_le (sub_nonneg.mpr (hab i).le)
    linarith
  have hb'_mem : b' ∈ BracketingCover.closedUnitCube d :=
    BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦
      ⟨(BracketingCover.mem_closedUnitCube_iff.mp ha i).1.trans (hab' i),
        (hb'b i).trans (BracketingCover.mem_closedUnitCube_iff.mp hb i).2⟩
  refine ⟨Discrepancy.axisBox a b', ⟨a, ha, b', hb'_mem, rfl⟩,
    BracketingCover.axisBox_mono le_rfl hb'b, ?_⟩
  rw [Discrepancy.volume_real_axisBox hab']
  have hprod : (∏ i : Fin d, (b' i - a i)) = ρ ^ d * ∏ i : Fin d, (b i - a i) := by
    have hdiff : ∀ i : Fin d, b' i - a i = ρ * (b i - a i) := fun i ↦ by simp [b']
    simp_rw [hdiff, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod, ← Discrepancy.volume_real_axisBox (fun i ↦ (hab i).le),
    rpow_inv_natCast_pow hq_pos.le hd, div_mul_cancel₀ _ hvol_pos.ne']

private lemma exists_torusInterval_subset_volume_eq {a b r : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hr₀ : 0 < r) (hr : r ≤ volume.real (torusInterval a b)) :
    ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      torusInterval u v ⊆ torusInterval a b ∧ volume.real (torusInterval u v) = r := by
  have hvol := volume_real_torusInterval ha hb
  by_cases hab : a < b
  · simp only [hab, ↓reduceIte] at hvol
    rw [hvol] at hr
    have hu : a ∈ Set.Icc (0 : ℝ) 1 := ha
    have hv : a + r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [hb.2]⟩
    have hlt : a < a + r := lt_add_of_pos_right a hr₀
    refine ⟨a, hu, a + r, hv, ?_, ?_⟩
    · rw [torusInterval_of_lt hlt, torusInterval_of_lt hab]
      exact Set.Ioo_subset_Ioo_right (by linarith)
    · simp [volume_real_torusInterval hu hv, hlt]
  · have hba : b < a := by
      by_contra hle
      have heq : a = b := le_antisymm (not_lt.mp hle) (not_lt.mp hab)
      subst heq
      rw [torusInterval_self, measureReal_empty] at hr
      linarith
    simp only [hab, hba, ↓reduceIte] at hvol
    rw [hvol] at hr
    by_cases hfit : r ≤ 1 - a
    · have hv : a + r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith⟩
      have hlt : a < a + r := lt_add_of_pos_right a hr₀
      refine ⟨a, ha, a + r, hv, ?_, ?_⟩
      · rw [torusInterval_of_lt hlt, torusInterval_of_gt hba]
        intro z hz
        exact ⟨⟨by linarith [ha.1, hz.1], by linarith [hv.2, hz.2]⟩,
          fun hza ↦ by linarith [hz.1, hza.2]⟩
      · simp [volume_real_torusInterval ha hv, hlt]
    · push Not at hfit
      set v := r - (1 - a)
      have hv_le_b : v ≤ b := by linarith
      have hv_pos : 0 < v := sub_pos.mpr hfit
      have hv : v ∈ Set.Icc (0 : ℝ) 1 := ⟨hv_pos.le, hv_le_b.trans hb.2⟩
      have hva : v < a := hv_le_b.trans_lt hba
      refine ⟨a, ha, v, hv, ?_, ?_⟩
      · rw [torusInterval_of_gt hva, torusInterval_of_gt hba]
        exact Set.sdiff_subset_sdiff_right (Set.Icc_subset_Icc hv_le_b le_rfl)
      · rw [volume_real_torusInterval ha hv]
        simp only [hva.not_gt, hva, ↓reduceIte]
        ring

/-- Continuous downward volume shrinking on the torus: for $d \ge 1$ and $\varepsilon \ge 0$, every
torus box $B \in \widetilde{\mathcal{B}}_d(\varepsilon)$ contains a torus sub-box
$B' \in \widetilde{\mathcal{R}}_d$ of exact volume $\varepsilon$. -/
theorem exists_subset_mem_torusBoxes_volume_eq {d : ℕ} {ε : ℝ} {B : Set (Fin d → ℝ)}
    (hd : 1 ≤ d) (hε : 0 ≤ ε) (hB : B ∈ torusLargeBoxes d ε) :
    ∃ B' ∈ torusBoxes d, B' ⊆ B ∧ volume.real B' = ε := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · exact ⟨∅, empty_mem_torusBoxes hd, Set.empty_subset B, measureReal_empty⟩
  rcases mem_torusLargeBoxes_iff.mp hB with ⟨⟨a, ha, b, hb, rfl⟩, hε_le⟩
  have hvol_pos : 0 < volume.real (torusBox a b) := hε_pos.trans_le hε_le
  have hvol_prod : volume.real (torusBox a b) =
      ∏ i : Fin d, volume.real (torusInterval (a i) (b i)) := by
    rw [measureReal_def, torusBox_def, volume_pi_pi, ENNReal.toReal_prod]
    rfl
  have hℓ_pos : ∀ i : Fin d, 0 < volume.real (torusInterval (a i) (b i)) := fun i ↦ by
    by_contra hle
    have hzero : volume.real (torusInterval (a i) (b i)) = 0 :=
      le_antisymm (not_lt.mp hle) (volume_real_torusInterval_nonneg _ _)
    exact hvol_pos.ne' (hvol_prod.trans (Finset.prod_eq_zero (Finset.mem_univ i) hzero))
  set q := ε / volume.real (torusBox a b)
  have hq_pos : 0 < q := div_pos hε_pos hvol_pos
  have hq_le : q ≤ 1 := (div_le_one hvol_pos).mpr hε_le
  set ρ := q ^ (1 / (d : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hq_pos _
  have hρ_le : ρ ≤ 1 := Real.rpow_le_one hq_pos.le hq_le (by positivity)
  have hex : ∀ i : Fin d, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      torusInterval u v ⊆ torusInterval (a i) (b i) ∧
        volume.real (torusInterval u v) = ρ * volume.real (torusInterval (a i) (b i)) := fun i ↦
    exists_torusInterval_subset_volume_eq
      (BracketingCover.mem_closedUnitCube_iff.mp ha i)
      (BracketingCover.mem_closedUnitCube_iff.mp hb i)
      (mul_pos hρ_pos (hℓ_pos i))
      (mul_le_of_le_one_left (hℓ_pos i).le hρ_le)
  choose u hu v hv hsub hmeas using hex
  have hu_mem : u ∈ BracketingCover.closedUnitCube d :=
    BracketingCover.mem_closedUnitCube_iff.mpr hu
  have hv_mem : v ∈ BracketingCover.closedUnitCube d :=
    BracketingCover.mem_closedUnitCube_iff.mpr hv
  refine ⟨torusBox u v, ⟨u, hu_mem, v, hv_mem, rfl⟩,
    fun z hz ↦ mem_torusBox_iff.mpr fun i ↦ hsub i (mem_torusBox_iff.mp hz i), ?_⟩
  have hvol_uv : volume.real (torusBox u v) =
      ∏ i : Fin d, volume.real (torusInterval (u i) (v i)) := by
    rw [measureReal_def, torusBox_def, volume_pi_pi, ENNReal.toReal_prod]
    rfl
  rw [hvol_uv]
  simp_rw [hmeas, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← hvol_prod, rpow_inv_natCast_pow hq_pos.le hd, div_mul_cancel₀ _ hvol_pos.ne']

end TorusBoxes

/-! ### 2. Dispersion, Minimal Dispersion, and Inverse Minimal Dispersion -/

section Functionals

/-- Cube dispersion $\mathrm{disp}(P) = \sup\{\lambda^d(B) : B \in \mathcal{R}_d,\; B \cap P =
\emptyset\}$ of a point set $P \subseteq \mathbb{R}^d$. -/
noncomputable def dispersion {d : ℕ} (P : Set (Fin d → ℝ)) : ℝ :=
  sSup {v : ℝ | ∃ B ∈ BracketingCover.unanchoredBoxes d, Disjoint B P ∧ v = volume.real B}

theorem dispersion_def {d : ℕ} (P : Set (Fin d → ℝ)) :
    dispersion P =
      sSup {v : ℝ | ∃ B ∈ BracketingCover.unanchoredBoxes d, Disjoint B P ∧ v = volume.real B} :=
  by rfl

/-- Torus dispersion $\widetilde{\mathrm{disp}}(P) = \sup\{\lambda^d(B) : B \in
\widetilde{\mathcal{R}}_d,\; B \cap P = \emptyset\}$ of a point set $P \subseteq \mathbb{R}^d$. -/
noncomputable def torusDispersion {d : ℕ} (P : Set (Fin d → ℝ)) : ℝ :=
  sSup {v : ℝ | ∃ B ∈ torusBoxes d, Disjoint B P ∧ v = volume.real B}

theorem torusDispersion_def {d : ℕ} (P : Set (Fin d → ℝ)) :
    torusDispersion P =
      sSup {v : ℝ | ∃ B ∈ torusBoxes d, Disjoint B P ∧ v = volume.real B} := by
  rfl

private lemma bddAbove_emptyBoxVolumes {d : ℕ} {𝓕 : Set (Set (Fin d → ℝ))}
    (hle : ∀ B ∈ 𝓕, volume.real B ≤ 1) (P : Set (Fin d → ℝ)) :
    BddAbove {v : ℝ | ∃ B ∈ 𝓕, Disjoint B P ∧ v = volume.real B} :=
  ⟨1, fun _ ⟨B, hB, _, hv⟩ ↦ hv ▸ hle B hB⟩

private lemma sSup_emptyBoxVolumes_nonneg {d : ℕ} {𝓕 : Set (Set (Fin d → ℝ))}
    (hle : ∀ B ∈ 𝓕, volume.real B ≤ 1) (P : Set (Fin d → ℝ)) :
    0 ≤ sSup {v : ℝ | ∃ B ∈ 𝓕, Disjoint B P ∧ v = volume.real B} := by
  set S := {v : ℝ | ∃ B ∈ 𝓕, Disjoint B P ∧ v = volume.real B}
  by_cases hne : S.Nonempty
  · rcases hne with ⟨v, B, hB, hdisj, rfl⟩
    exact measureReal_nonneg.trans
      (le_csSup (bddAbove_emptyBoxVolumes hle P) ⟨B, hB, hdisj, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

private lemma sSup_emptyBoxVolumes_le_one {d : ℕ} {𝓕 : Set (Set (Fin d → ℝ))}
    (hle : ∀ B ∈ 𝓕, volume.real B ≤ 1) (P : Set (Fin d → ℝ)) :
    sSup {v : ℝ | ∃ B ∈ 𝓕, Disjoint B P ∧ v = volume.real B} ≤ 1 := by
  set S := {v : ℝ | ∃ B ∈ 𝓕, Disjoint B P ∧ v = volume.real B}
  by_cases hne : S.Nonempty
  · exact csSup_le hne fun _ ⟨B, hB, _, hv⟩ ↦ hv ▸ hle B hB
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact zero_le_one

private lemma sSup_emptyBoxVolumes_anti {d : ℕ} {𝓕 : Set (Set (Fin d → ℝ))}
    (hle : ∀ B ∈ 𝓕, volume.real B ≤ 1) {P₁ P₂ : Set (Fin d → ℝ)} (h : P₁ ⊆ P₂) :
    sSup {v : ℝ | ∃ B ∈ 𝓕, Disjoint B P₂ ∧ v = volume.real B} ≤
      sSup {v : ℝ | ∃ B ∈ 𝓕, Disjoint B P₁ ∧ v = volume.real B} := by
  set S₂ := {v : ℝ | ∃ B ∈ 𝓕, Disjoint B P₂ ∧ v = volume.real B}
  by_cases hne : S₂.Nonempty
  · exact csSup_le_csSup (bddAbove_emptyBoxVolumes hle P₁) hne
      fun _ ⟨B, hB, hdisj, hv⟩ ↦ ⟨B, hB, hdisj.mono_right h, hv⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact sSup_emptyBoxVolumes_nonneg hle P₁

private lemma sSup_emptyBoxVolumes_le_iff {d : ℕ} {𝓕 : Set (Set (Fin d → ℝ))}
    (hle : ∀ B ∈ 𝓕, volume.real B ≤ 1) {P : Set (Fin d → ℝ)} {ε : ℝ} (hε : 0 ≤ ε) :
    sSup {v : ℝ | ∃ B ∈ 𝓕, Disjoint B P ∧ v = volume.real B} ≤ ε ↔
      ∀ B ∈ 𝓕, Disjoint B P → volume.real B ≤ ε := by
  set S := {v : ℝ | ∃ B ∈ 𝓕, Disjoint B P ∧ v = volume.real B}
  refine ⟨fun h B hB hdisj ↦
    (le_csSup (bddAbove_emptyBoxVolumes hle P) ⟨B, hB, hdisj, rfl⟩).trans h, fun h ↦ ?_⟩
  by_cases hne : S.Nonempty
  · exact csSup_le hne fun _ ⟨B, hB, hdisj, hv⟩ ↦ hv ▸ h B hB hdisj
  · rwa [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

private lemma volume_real_le_one_of_mem_unanchoredBoxes {d : ℕ} {B : Set (Fin d → ℝ)}
    (hB : B ∈ BracketingCover.unanchoredBoxes d) : volume.real B ≤ 1 :=
  BracketingCover.volume_real_le_one_of_subset_closedUnitCube
    (BracketingCover.subset_closedUnitCube_of_mem_unanchoredBoxes hB)

/-- Cube dispersion is nonnegative for every $P \subseteq \mathbb{R}^d$. -/
theorem dispersion_nonneg {d : ℕ} (P : Set (Fin d → ℝ)) : 0 ≤ dispersion P :=
  sSup_emptyBoxVolumes_nonneg (fun _ ↦ volume_real_le_one_of_mem_unanchoredBoxes) P

/-- Cube dispersion is bounded above by $1$ for every $P \subseteq \mathbb{R}^d$. -/
theorem dispersion_le_one {d : ℕ} (P : Set (Fin d → ℝ)) : dispersion P ≤ 1 :=
  sSup_emptyBoxVolumes_le_one (fun _ ↦ volume_real_le_one_of_mem_unanchoredBoxes) P

/-- Cube dispersion is antitone with respect to set inclusion. -/
theorem dispersion_anti {d : ℕ} {P₁ P₂ : Set (Fin d → ℝ)} (h : P₁ ⊆ P₂) :
    dispersion P₂ ≤ dispersion P₁ :=
  sSup_emptyBoxVolumes_anti (fun _ ↦ volume_real_le_one_of_mem_unanchoredBoxes) h

/-- Every empty cube box disjoint from $P$ has volume at most `dispersion P`. -/
theorem volume_real_le_dispersion {d : ℕ} {P B : Set (Fin d → ℝ)}
    (hB : B ∈ BracketingCover.unanchoredBoxes d) (hdisj : Disjoint B P) :
    volume.real B ≤ dispersion P :=
  le_csSup (bddAbove_emptyBoxVolumes (fun _ ↦ volume_real_le_one_of_mem_unanchoredBoxes) P)
    ⟨B, hB, hdisj, rfl⟩

@[simp, grind =]
theorem dispersion_empty (d : ℕ) : dispersion (∅ : Set (Fin d → ℝ)) = 1 := by
  refine le_antisymm (dispersion_le_one ∅) ?_
  rcases largeBoxes_nonempty (d := d) (ε := 1) le_rfl with ⟨B, hB⟩
  rcases mem_largeBoxes_iff.mp hB with ⟨hB_mem, hvol⟩
  exact hvol.trans (volume_real_le_dispersion hB_mem (Set.disjoint_empty B))

/-- For $\varepsilon \ge 0$, `dispersion P ≤ ε` iff every empty box in $\mathcal{R}_d$ disjoint
from $P$ has volume at most $\varepsilon$. -/
theorem dispersion_le_iff {d : ℕ} {P : Set (Fin d → ℝ)} {ε : ℝ} (hε : 0 ≤ ε) :
    dispersion P ≤ ε ↔
      ∀ B ∈ BracketingCover.unanchoredBoxes d, Disjoint B P → volume.real B ≤ ε :=
  sSup_emptyBoxVolumes_le_iff (fun _ ↦ volume_real_le_one_of_mem_unanchoredBoxes) hε

private lemma sSup_emptyBoxVolumes_le_iff_nonempty_inter {d : ℕ} {𝓕 : Set (Set (Fin d → ℝ))}
    (hle : ∀ B ∈ 𝓕, volume.real B ≤ 1) {P : Set (Fin d → ℝ)} {ε : ℝ} (hε : 0 ≤ ε) :
    sSup {v : ℝ | ∃ B ∈ 𝓕, Disjoint B P ∧ v = volume.real B} ≤ ε ↔
      ∀ B ∈ 𝓕, ε < volume.real B → (B ∩ P).Nonempty := by
  rw [sSup_emptyBoxVolumes_le_iff hle hε]
  refine ⟨fun h B hB hlt ↦ Set.not_disjoint_iff_nonempty_inter.mp fun hdisj ↦
    hlt.not_ge (h B hB hdisj), fun h B hB hdisj ↦ ?_⟩
  by_contra hlt; push Not at hlt
  exact Set.not_disjoint_iff_nonempty_inter.mpr (h B hB hlt) hdisj

/-- Piercing characterization of cube dispersion: for $\varepsilon \ge 0$, `dispersion P ≤ ε` iff
every box in $\mathcal{R}_d$ of volume strictly greater than $\varepsilon$ intersects $P$. -/
theorem dispersion_le_iff_nonempty_inter {d : ℕ} {P : Set (Fin d → ℝ)} {ε : ℝ} (hε : 0 ≤ ε) :
    dispersion P ≤ ε ↔
      ∀ B ∈ BracketingCover.unanchoredBoxes d, ε < volume.real B → (B ∩ P).Nonempty :=
  sSup_emptyBoxVolumes_le_iff_nonempty_inter (fun _ ↦ volume_real_le_one_of_mem_unanchoredBoxes) hε

/-- Torus dispersion is nonnegative for every $P \subseteq \mathbb{R}^d$. -/
theorem torusDispersion_nonneg {d : ℕ} (P : Set (Fin d → ℝ)) : 0 ≤ torusDispersion P :=
  sSup_emptyBoxVolumes_nonneg (fun _ ↦ volume_real_le_one_of_mem_torusBoxes) P

/-- Torus dispersion is bounded above by $1$ for every $P \subseteq \mathbb{R}^d$. -/
theorem torusDispersion_le_one {d : ℕ} (P : Set (Fin d → ℝ)) : torusDispersion P ≤ 1 :=
  sSup_emptyBoxVolumes_le_one (fun _ ↦ volume_real_le_one_of_mem_torusBoxes) P

/-- Torus dispersion is antitone with respect to set inclusion. -/
theorem torusDispersion_anti {d : ℕ} {P₁ P₂ : Set (Fin d → ℝ)} (h : P₁ ⊆ P₂) :
    torusDispersion P₂ ≤ torusDispersion P₁ :=
  sSup_emptyBoxVolumes_anti (fun _ ↦ volume_real_le_one_of_mem_torusBoxes) h

/-- Every empty torus box disjoint from $P$ has volume at most `torusDispersion P`. -/
theorem volume_real_le_torusDispersion {d : ℕ} {P B : Set (Fin d → ℝ)}
    (hB : B ∈ torusBoxes d) (hdisj : Disjoint B P) :
    volume.real B ≤ torusDispersion P :=
  le_csSup (bddAbove_emptyBoxVolumes (fun _ ↦ volume_real_le_one_of_mem_torusBoxes) P)
    ⟨B, hB, hdisj, rfl⟩

@[simp, grind =]
theorem torusDispersion_empty (d : ℕ) : torusDispersion (∅ : Set (Fin d → ℝ)) = 1 := by
  refine le_antisymm (torusDispersion_le_one ∅) ?_
  have hmem : torusBox (0 : Fin d → ℝ) 1 ∈ torusBoxes d :=
    ⟨0, BracketingCover.zero_mem_closedUnitCube d,
      1, BracketingCover.one_mem_closedUnitCube d, rfl⟩
  simpa [volume_real_torusBox_zero_one] using
    volume_real_le_torusDispersion hmem (Set.disjoint_empty (torusBox 0 1))

/-- For $\varepsilon \ge 0$, `torusDispersion P ≤ ε` iff every empty box in
$\widetilde{\mathcal{R}}_d$ disjoint from $P$ has volume at most $\varepsilon$. -/
theorem torusDispersion_le_iff {d : ℕ} {P : Set (Fin d → ℝ)} {ε : ℝ} (hε : 0 ≤ ε) :
    torusDispersion P ≤ ε ↔ ∀ B ∈ torusBoxes d, Disjoint B P → volume.real B ≤ ε :=
  sSup_emptyBoxVolumes_le_iff (fun _ ↦ volume_real_le_one_of_mem_torusBoxes) hε

/-- Piercing characterization of torus dispersion: for $\varepsilon \ge 0$,
`torusDispersion P ≤ ε` iff every torus box in $\widetilde{\mathcal{R}}_d$ of volume strictly
greater than $\varepsilon$ intersects $P$. -/
theorem torusDispersion_le_iff_nonempty_inter {d : ℕ} {P : Set (Fin d → ℝ)} {ε : ℝ}
    (hε : 0 ≤ ε) :
    torusDispersion P ≤ ε ↔
      ∀ B ∈ torusBoxes d, ε < volume.real B → (B ∩ P).Nonempty :=
  sSup_emptyBoxVolumes_le_iff_nonempty_inter (fun _ ↦ volume_real_le_one_of_mem_torusBoxes) hε

/-- Minimal cube dispersion $\mathrm{disp}^*(n, d) = \inf\{\mathrm{disp}(P) : P \subseteq [0, 1]^d,
\; |P| = n\}$. -/
noncomputable def minDispersion (n d : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ P : Finset (Fin d → ℝ),
    (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d ∧ P.card = n ∧
      v = dispersion (P : Set (Fin d → ℝ))}

theorem minDispersion_def (n d : ℕ) :
    minDispersion n d = sInf {v : ℝ | ∃ P : Finset (Fin d → ℝ),
      (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d ∧ P.card = n ∧
        v = dispersion (P : Set (Fin d → ℝ))} := by
  rfl

/-- Minimal torus dispersion $\widetilde{\mathrm{disp}}^*(n, d) = \inf\{\widetilde{\mathrm{disp}}
(P) : P \subseteq [0, 1]^d,\; |P| = n\}$. -/
noncomputable def torusMinDispersion (n d : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ P : Finset (Fin d → ℝ),
    (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d ∧ P.card = n ∧
      v = torusDispersion (P : Set (Fin d → ℝ))}

theorem torusMinDispersion_def (n d : ℕ) :
    torusMinDispersion n d = sInf {v : ℝ | ∃ P : Finset (Fin d → ℝ),
      (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d ∧ P.card = n ∧
        v = torusDispersion (P : Set (Fin d → ℝ))} := by
  rfl

/-- For $d \ge 1$, the closed unit cube $[0, 1]^d$ is infinite. -/
theorem infinite_closedUnitCube {d : ℕ} (hd : 1 ≤ d) :
    (BracketingCover.closedUnitCube d).Infinite := by
  let g : ℕ → Fin d → ℝ := fun k _ ↦ 1 / ((k : ℝ) + 1)
  have hg_inj : Function.Injective g := fun k₁ k₂ h ↦ by
    have h0 := congrFun h ⟨0, hd⟩
    simp only [g, one_div, inv_inj, add_left_inj, Nat.cast_inj] at h0
    exact h0
  have hg_mem : ∀ k, g k ∈ BracketingCover.closedUnitCube d := fun k ↦
    BracketingCover.mem_closedUnitCube_iff.mpr fun _ ↦
      ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)⟩
  exact Set.infinite_of_injective_forall_mem hg_inj hg_mem

/-- For $d \ge 1$ and every $n \in \mathbb{N}$, $[0, 1]^d$ contains a finite subset of exact
cardinality $n$. -/
theorem exists_finset_subset_closedUnitCube_card_eq {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∃ P : Finset (Fin d → ℝ),
      (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d ∧ P.card = n :=
  (infinite_closedUnitCube hd).exists_subset_card_eq n

private lemma sInf_finsetCard_nonneg {d : ℕ} {f : Set (Fin d → ℝ) → ℝ}
    (hf : ∀ s, 0 ≤ f s) (n : ℕ) :
    0 ≤ sInf {v : ℝ | ∃ P : Finset (Fin d → ℝ),
      (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d ∧ P.card = n ∧
        v = f (P : Set (Fin d → ℝ))} := by
  set S := {v : ℝ | ∃ P : Finset (Fin d → ℝ),
    (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d ∧ P.card = n ∧
      v = f (P : Set (Fin d → ℝ))}
  by_cases hne : S.Nonempty
  · exact le_csInf hne fun _ ⟨_, _, _, hv⟩ ↦ hv ▸ hf _
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

private lemma sInf_finsetCard_le_of_mem {n d : ℕ} {f : Set (Fin d → ℝ) → ℝ}
    (hf : ∀ s, 0 ≤ f s) {P : Finset (Fin d → ℝ)}
    (hP : (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d) (hcard : P.card = n) :
    sInf {v : ℝ | ∃ Q : Finset (Fin d → ℝ),
      (Q : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d ∧ Q.card = n ∧
        v = f (Q : Set (Fin d → ℝ))} ≤ f (P : Set (Fin d → ℝ)) :=
  csInf_le ⟨0, fun _ ⟨_, _, _, hv⟩ ↦ hv ▸ hf _⟩ ⟨P, hP, hcard, rfl⟩

private lemma sInf_finsetCard_le_of_card_le {n d : ℕ} {f : Set (Fin d → ℝ) → ℝ}
    (hf₀ : ∀ s, 0 ≤ f s) (hanti : ∀ ⦃s₁ s₂⦄, s₁ ⊆ s₂ → f s₂ ≤ f s₁)
    (hd : 1 ≤ d) {P : Finset (Fin d → ℝ)}
    (hP : (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d) (hcard : P.card ≤ n) :
    sInf {v : ℝ | ∃ Q : Finset (Fin d → ℝ),
      (Q : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d ∧ Q.card = n ∧
        v = f (Q : Set (Fin d → ℝ))} ≤ f (P : Set (Fin d → ℝ)) := by
  classical
  have hinf : (BracketingCover.closedUnitCube d \ (P : Set (Fin d → ℝ))).Infinite :=
    (infinite_closedUnitCube hd).sdiff P.finite_toSet
  obtain ⟨Q, hQ_sub, hQ_card⟩ := hinf.exists_subset_card_eq (n - P.card)
  have hdisj : Disjoint P Q := Finset.disjoint_left.mpr fun x hxP hxQ ↦
    (hQ_sub (Finset.mem_coe.mpr hxQ)).2 (Finset.mem_coe.mpr hxP)
  have hPQ_sub : ((P ∪ Q : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) ⊆
      BracketingCover.closedUnitCube d := by
    rw [Finset.coe_union]
    exact Set.union_subset hP (hQ_sub.trans Set.sdiff_subset)
  have hPQ_card : (P ∪ Q).card = n := by
    rw [Finset.card_union_of_disjoint hdisj, hQ_card, Nat.add_sub_of_le hcard]
  exact (sInf_finsetCard_le_of_mem hf₀ hPQ_sub hPQ_card).trans
    (hanti (Finset.coe_subset.mpr Finset.subset_union_left))

private lemma sInf_finsetCard_le_of_range {n d : ℕ} {f : Set (Fin d → ℝ) → ℝ}
    (hf₀ : ∀ s, 0 ≤ f s) (hanti : ∀ ⦃s₁ s₂⦄, s₁ ⊆ s₂ → f s₂ ≤ f s₁)
    (hd : 1 ≤ d) {X : Fin n → Fin d → ℝ} (hX : ∀ k, X k ∈ BracketingCover.closedUnitCube d) :
    sInf {v : ℝ | ∃ Q : Finset (Fin d → ℝ),
      (Q : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d ∧ Q.card = n ∧
        v = f (Q : Set (Fin d → ℝ))} ≤ f (Set.range X) := by
  classical
  let P : Finset (Fin d → ℝ) := Finset.univ.image X
  have hcoe : (P : Set (Fin d → ℝ)) = Set.range X := by simp [P]
  have hP : (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d := by
    rw [hcoe]; rintro _ ⟨k, rfl⟩; exact hX k
  rw [← hcoe]
  exact sInf_finsetCard_le_of_card_le hf₀ hanti hd hP (Finset.card_image_le.trans (by simp))

/-- Minimal cube dispersion is nonnegative for all $n, d \in \mathbb{N}$. -/
theorem minDispersion_nonneg (n d : ℕ) : 0 ≤ minDispersion n d :=
  sInf_finsetCard_nonneg dispersion_nonneg n

/-- Every $n$-element subset $P \subseteq [0, 1]^d$ bounds `minDispersion n d` from above. -/
theorem minDispersion_le_of_mem {n d : ℕ} {P : Finset (Fin d → ℝ)}
    (hP : (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d) (hcard : P.card = n) :
    minDispersion n d ≤ dispersion (P : Set (Fin d → ℝ)) :=
  sInf_finsetCard_le_of_mem dispersion_nonneg hP hcard

/-- For $d \ge 1$, minimal cube dispersion is bounded above by $1$. -/
theorem minDispersion_le_one {n d : ℕ} (hd : 1 ≤ d) : minDispersion n d ≤ 1 := by
  obtain ⟨P, hP, hcard⟩ := exists_finset_subset_closedUnitCube_card_eq hd n
  exact (minDispersion_le_of_mem hP hcard).trans (dispersion_le_one _)

/-- For $d \ge 1$, the $0$-point minimal cube dispersion equals $1$. -/
theorem minDispersion_zero {d : ℕ} (hd : 1 ≤ d) : minDispersion 0 d = 1 := by
  refine le_antisymm (minDispersion_le_one hd) (le_csInf ⟨1, ∅, by simp, rfl, by simp⟩ ?_)
  rintro _ ⟨P, _, hcard, rfl⟩; rw [Finset.card_eq_zero.mp hcard]; simp

/-- For $d \ge 1$, any subset $P \subseteq [0, 1]^d$ of cardinality at most $n$ satisfies
`minDispersion n d ≤ dispersion P`. -/
theorem minDispersion_le_of_card_le {n d : ℕ} {P : Finset (Fin d → ℝ)} (hd : 1 ≤ d)
    (hP : (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d) (hcard : P.card ≤ n) :
    minDispersion n d ≤ dispersion (P : Set (Fin d → ℝ)) :=
  sInf_finsetCard_le_of_card_le dispersion_nonneg (fun _ _ h ↦ dispersion_anti h) hd hP hcard

/-- For $d \ge 1$, any $n$-tuple $X : \mathrm{Fin}\,n \to [0, 1]^d$ satisfies
`minDispersion n d ≤ dispersion (Set.range X)`. -/
theorem minDispersion_le_of_range {n d : ℕ} {X : Fin n → Fin d → ℝ} (hd : 1 ≤ d)
    (hX : ∀ k, X k ∈ BracketingCover.closedUnitCube d) :
    minDispersion n d ≤ dispersion (Set.range X) :=
  sInf_finsetCard_le_of_range dispersion_nonneg (fun _ _ h ↦ dispersion_anti h) hd hX

/-- For $d \ge 1$, `minDispersion n d` is nonincreasing in $n$. -/
theorem minDispersion_anti {d n₁ n₂ : ℕ} (hd : 1 ≤ d) (hn : n₁ ≤ n₂) :
    minDispersion n₂ d ≤ minDispersion n₁ d := by
  obtain ⟨P₀, hP₀, hcard₀⟩ := exists_finset_subset_closedUnitCube_card_eq hd n₁
  refine le_csInf ⟨dispersion (P₀ : Set (Fin d → ℝ)), P₀, hP₀, hcard₀, rfl⟩ ?_
  rintro _ ⟨P, hP, rfl, rfl⟩; exact minDispersion_le_of_card_le hd hP hn

/-- Lower-bound characterization of `minDispersion n d` for $d \ge 1$. -/
theorem le_minDispersion_iff {n d : ℕ} {c : ℝ} (hd : 1 ≤ d) :
    c ≤ minDispersion n d ↔ ∀ P : Finset (Fin d → ℝ),
      (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d → P.card = n →
        c ≤ dispersion (P : Set (Fin d → ℝ)) := by
  refine ⟨fun h P hP hcard ↦ h.trans (minDispersion_le_of_mem hP hcard), fun h ↦ ?_⟩
  obtain ⟨P₀, hP₀, hcard₀⟩ := exists_finset_subset_closedUnitCube_card_eq hd n
  exact le_csInf ⟨dispersion (P₀ : Set (Fin d → ℝ)), P₀, hP₀, hcard₀, rfl⟩
    fun _ ⟨P, hP, hcard, hv⟩ ↦ hv ▸ h P hP hcard

/-- Minimal torus dispersion is nonnegative for all $n, d \in \mathbb{N}$. -/
theorem torusMinDispersion_nonneg (n d : ℕ) : 0 ≤ torusMinDispersion n d :=
  sInf_finsetCard_nonneg torusDispersion_nonneg n

/-- Every $n$-element subset $P \subseteq [0, 1]^d$ bounds `torusMinDispersion n d` from above. -/
theorem torusMinDispersion_le_of_mem {n d : ℕ} {P : Finset (Fin d → ℝ)}
    (hP : (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d) (hcard : P.card = n) :
    torusMinDispersion n d ≤ torusDispersion (P : Set (Fin d → ℝ)) :=
  sInf_finsetCard_le_of_mem torusDispersion_nonneg hP hcard

/-- For $d \ge 1$, minimal torus dispersion is bounded above by $1$. -/
theorem torusMinDispersion_le_one {n d : ℕ} (hd : 1 ≤ d) : torusMinDispersion n d ≤ 1 := by
  obtain ⟨P, hP, hcard⟩ := exists_finset_subset_closedUnitCube_card_eq hd n
  exact (torusMinDispersion_le_of_mem hP hcard).trans (torusDispersion_le_one _)

/-- For $d \ge 1$, the $0$-point minimal torus dispersion equals $1$. -/
theorem torusMinDispersion_zero {d : ℕ} (hd : 1 ≤ d) : torusMinDispersion 0 d = 1 := by
  refine le_antisymm (torusMinDispersion_le_one hd) (le_csInf ⟨1, ∅, by simp, rfl, by simp⟩ ?_)
  rintro _ ⟨P, _, hcard, rfl⟩; rw [Finset.card_eq_zero.mp hcard]; simp

/-- For $d \ge 1$, any subset $P \subseteq [0, 1]^d$ of cardinality at most $n$ satisfies
`torusMinDispersion n d ≤ torusDispersion P`. -/
theorem torusMinDispersion_le_of_card_le {n d : ℕ} {P : Finset (Fin d → ℝ)} (hd : 1 ≤ d)
    (hP : (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d) (hcard : P.card ≤ n) :
    torusMinDispersion n d ≤ torusDispersion (P : Set (Fin d → ℝ)) :=
  sInf_finsetCard_le_of_card_le torusDispersion_nonneg
    (fun _ _ h ↦ torusDispersion_anti h) hd hP hcard

/-- For $d \ge 1$, any $n$-tuple $X : \mathrm{Fin}\,n \to [0, 1]^d$ satisfies
`torusMinDispersion n d ≤ torusDispersion (Set.range X)`. -/
theorem torusMinDispersion_le_of_range {n d : ℕ} {X : Fin n → Fin d → ℝ} (hd : 1 ≤ d)
    (hX : ∀ k, X k ∈ BracketingCover.closedUnitCube d) :
    torusMinDispersion n d ≤ torusDispersion (Set.range X) :=
  sInf_finsetCard_le_of_range torusDispersion_nonneg
    (fun _ _ h ↦ torusDispersion_anti h) hd hX

/-- For $d \ge 1$, `torusMinDispersion n d` is nonincreasing in $n$. -/
theorem torusMinDispersion_anti {d n₁ n₂ : ℕ} (hd : 1 ≤ d) (hn : n₁ ≤ n₂) :
    torusMinDispersion n₂ d ≤ torusMinDispersion n₁ d := by
  obtain ⟨P₀, hP₀, hcard₀⟩ := exists_finset_subset_closedUnitCube_card_eq hd n₁
  refine le_csInf ⟨torusDispersion (P₀ : Set (Fin d → ℝ)), P₀, hP₀, hcard₀, rfl⟩ ?_
  rintro _ ⟨P, hP, rfl, rfl⟩; exact torusMinDispersion_le_of_card_le hd hP hn

/-- Lower-bound characterization of `torusMinDispersion n d` for $d \ge 1$. -/
theorem le_torusMinDispersion_iff {n d : ℕ} {c : ℝ} (hd : 1 ≤ d) :
    c ≤ torusMinDispersion n d ↔ ∀ P : Finset (Fin d → ℝ),
      (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d → P.card = n →
        c ≤ torusDispersion (P : Set (Fin d → ℝ)) := by
  refine ⟨fun h P hP hcard ↦ h.trans (torusMinDispersion_le_of_mem hP hcard), fun h ↦ ?_⟩
  obtain ⟨P₀, hP₀, hcard₀⟩ := exists_finset_subset_closedUnitCube_card_eq hd n
  exact le_csInf ⟨torusDispersion (P₀ : Set (Fin d → ℝ)), P₀, hP₀, hcard₀, rfl⟩
    fun _ ⟨P, hP, hcard, hv⟩ ↦ hv ▸ h P hP hcard

private lemma exists_midpoint_mem_Ioo {m : ℕ} {a b : ℝ} (hm : 1 ≤ m)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hlen : 2 / (m : ℝ) < b - a) :
    ∃ k : Fin m, (2 * (k : ℝ) + 1) / (2 * (m : ℝ)) ∈ Set.Ioo a b := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2m_pos : (0 : ℝ) < 2 * m := by positivity
  have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hmul_len : 2 < (b - a) * (m : ℝ) := (div_lt_iff₀ hm_pos).mp hlen
  let k₀ : ℕ := ⌊(m : ℝ) * a + 1 / 2⌋₊
  have hk₀_le : (k₀ : ℝ) ≤ (m : ℝ) * a + 1 / 2 := Nat.floor_le (by positivity)
  have hk₀_gt : (m : ℝ) * a + 1 / 2 < (k₀ : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2k_lt_b : 2 * (k₀ : ℝ) + 1 < b * (2 * (m : ℝ)) := by nlinarith
  have hk₀_lt_m : k₀ < m := by
    have hlt_r : (k₀ : ℝ) < m := by nlinarith
    exact_mod_cast hlt_r
  refine ⟨⟨k₀, hk₀_lt_m⟩, ?_, ?_⟩
  · rw [lt_div_iff₀ h2m_pos]; dsimp; linarith
  · rw [div_lt_iff₀ h2m_pos]; dsimp; exact h2k_lt_b

private lemma exists_midpoint_mem_torusInterval {m : ℕ} {a b : ℝ} (hm : 1 ≤ m)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (hlen : 2 / (m : ℝ) < volume.real (torusInterval a b)) :
    ∃ k : Fin m, (2 * (k : ℝ) + 1) / (2 * (m : ℝ)) ∈ torusInterval a b := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have h2m_pos : (0 : ℝ) < 2 * m := by positivity
  have hvol := volume_real_torusInterval ha hb
  by_cases hab : a < b
  · simp only [hab, ↓reduceIte] at hvol
    rw [torusInterval_of_lt hab]
    exact exists_midpoint_mem_Ioo hm ha.1 hb.2 (hvol ▸ hlen)
  · have hba : b < a := by
      by_contra hle
      have heq : a = b := le_antisymm (not_lt.mp hle) (not_lt.mp hab)
      subst heq
      rw [torusInterval_self, measureReal_empty] at hlen
      have hpos : (0 : ℝ) < 2 / (m : ℝ) := by positivity
      linarith
    simp only [hab, hba, ↓reduceIte] at hvol
    rw [hvol] at hlen
    rw [torusInterval_of_gt hba]
    by_cases hb_big : 1 / (m : ℝ) < b
    · refine ⟨⟨0, hm⟩, ⟨⟨by positivity, ?_⟩, fun hmem ↦ ?_⟩⟩
      · simp only [Nat.cast_zero, mul_zero, zero_add]
        rw [div_le_one h2m_pos]; linarith
      · simp only [Nat.cast_zero, mul_zero, zero_add, Set.mem_Icc] at hmem
        have hlt : 1 / (2 * (m : ℝ)) < b :=
          (div_lt_div_of_pos_left one_pos hm_pos (by linarith)).trans hb_big
        linarith [hmem.1]
    · have ha_small : 1 / (m : ℝ) < 1 - a := by
        have hsum : 1 / (m : ℝ) + 1 / (m : ℝ) < (1 - a) + b := by ring_nf at hlen ⊢; linarith
        linarith
      refine ⟨⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩, ⟨⟨by positivity, ?_⟩, fun hmem ↦ ?_⟩⟩
      · dsimp; rw [div_le_one h2m_pos, Nat.cast_sub hm, Nat.cast_one]; linarith
      · dsimp at hmem
        rw [Nat.cast_sub hm, Nat.cast_one] at hmem
        have hgt : a < (2 * ((m : ℝ) - 1) + 1) / (2 * (m : ℝ)) := by
          rw [lt_div_iff₀ h2m_pos]
          have hmul : 1 < (1 - a) * (m : ℝ) := (div_lt_iff₀ hm_pos).mp ha_small
          nlinarith
        linarith [hmem.2]

private lemma exists_interiorGrid_finset {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (P : Finset (Fin d → ℝ)), 1 ≤ m ∧ 2 / (m : ℝ) < ε ∧ 1 ≤ m ^ d ∧ P.card ≤ m ^ d ∧
      (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d ∧
      ∀ k : Fin d → Fin m, (fun i ↦ (2 * (k i : ℝ) + 1) / (2 * (m : ℝ))) ∈ P := by
  classical
  let m : ℕ := max 1 (⌈2 / ε⌉₊ + 1)
  have hm : 1 ≤ m := le_max_left _ _
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h2m_lt : 2 / (m : ℝ) < ε := by
    rw [div_lt_iff₀ hm_pos]
    have hlt_nat : ⌈2 / ε⌉₊ < m := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    have h1 : 2 / ε < (m : ℝ) := (Nat.le_ceil (2 / ε)).trans_lt (Nat.cast_lt.mpr hlt_nat)
    have h2 : 2 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp h1
    linarith
  let g : (Fin d → Fin m) → Fin d → ℝ := fun k i ↦ (2 * (k i : ℝ) + 1) / (2 * (m : ℝ))
  let P : Finset (Fin d → ℝ) := Finset.univ.image g
  have hP_sub : (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d := by
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨k, -, rfl⟩
    refine BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦ ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    have hki : ((k i : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast (k i).isLt
    linarith
  exact ⟨m, P, hm, h2m_lt, Nat.one_le_pow d m hm, Finset.card_image_le.trans (by simp), hP_sub,
    fun k ↦ Finset.mem_image_of_mem g (Finset.mem_univ k)⟩

/-- Uniform-grid finiteness on the cube: for every $d \in \mathbb{N}$ and $\varepsilon > 0$, there
exists $n \ge 1$ with `minDispersion n d ≤ ε`. -/
theorem exists_minDispersion_le_of_pos (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ minDispersion n d ≤ ε := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, le_rfl, (minDispersion_le_of_mem (P := Finset.univ) ?_ (by simp)).trans ?_⟩
    · intro x _; exact BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦ Fin.elim0 i
    · rw [dispersion_le_iff hε.le]
      intro B _ hdisj
      have hemp : B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        Set.disjoint_left.mp hdisj hx (Finset.mem_coe.mpr (Finset.mem_univ x))
      simp [hemp, hε.le]
  · obtain ⟨m, P, hm, h2m_lt, hn, hcard, hP_sub, hmem⟩ := exists_interiorGrid_finset hε
    refine ⟨m ^ d, hn, (minDispersion_le_of_card_le hd hP_sub hcard).trans ?_⟩
    rw [dispersion_le_iff_nonempty_inter hε.le]
    intro B hB hvol
    rcases BracketingCover.mem_unanchoredBoxes_iff.mp hB with ⟨a, ha, b, hb, rfl⟩
    have hvol_pos : 0 < volume.real (Discrepancy.axisBox a b) := hε.trans hvol
    have hab : ∀ i, a i ≤ b i := fun i ↦ by
      by_contra hlt; push Not at hlt
      have hemp : Discrepancy.axisBox a b = ∅ :=
        BracketingCover.axisBox_eq_empty_iff.mpr ⟨i, hlt.le⟩
      simp [hemp] at hvol_pos
    have hlen : ∀ i, ε < b i - a i := fun i ↦ by
      rw [Discrepancy.volume_real_axisBox hab] at hvol
      refine hvol.trans_le ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      refine mul_le_of_le_one_right (sub_nonneg.mpr (hab i))
        (Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (hab j)) fun j _ ↦ ?_)
      linarith [(BracketingCover.mem_closedUnitCube_iff.mp ha j).1,
        (BracketingCover.mem_closedUnitCube_iff.mp hb j).2]
    have hex : ∀ i : Fin d, ∃ k : Fin m,
        (2 * (k : ℝ) + 1) / (2 * (m : ℝ)) ∈ Set.Ioo (a i) (b i) := fun i ↦
      exists_midpoint_mem_Ioo hm
        (BracketingCover.mem_closedUnitCube_iff.mp ha i).1
        (BracketingCover.mem_closedUnitCube_iff.mp hb i).2
        (h2m_lt.trans (hlen i))
    choose k hk using hex
    exact ⟨fun i ↦ (2 * (k i : ℝ) + 1) / (2 * (m : ℝ)),
      Discrepancy.mem_axisBox.mpr fun i ↦ ⟨(hk i).1.le, (hk i).2⟩, Finset.mem_coe.mpr (hmem k)⟩

/-- Uniform-grid finiteness on the torus: for every $d \in \mathbb{N}$ and $\varepsilon > 0$, there
exists $n \ge 1$ with `torusMinDispersion n d ≤ ε`. -/
theorem exists_torusMinDispersion_le_of_pos (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, 1 ≤ n ∧ torusMinDispersion n d ≤ ε := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, le_rfl, (torusMinDispersion_le_of_mem (P := Finset.univ) ?_ (by simp)).trans ?_⟩
    · intro x _; exact BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦ Fin.elim0 i
    · rw [torusDispersion_le_iff hε.le]
      intro B _ hdisj
      have hemp : B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        Set.disjoint_left.mp hdisj hx (Finset.mem_coe.mpr (Finset.mem_univ x))
      simp [hemp, hε.le]
  · obtain ⟨m, P, hm, h2m_lt, hn, hcard, hP_sub, hmem⟩ := exists_interiorGrid_finset hε
    refine ⟨m ^ d, hn, (torusMinDispersion_le_of_card_le hd hP_sub hcard).trans ?_⟩
    rw [torusDispersion_le_iff_nonempty_inter hε.le]
    intro B hB hvol
    rcases mem_torusBoxes_iff.mp hB with ⟨a, ha, b, hb, rfl⟩
    have hprod : volume.real (torusBox a b) =
        ∏ i : Fin d, volume.real (torusInterval (a i) (b i)) := by
      rw [measureReal_def, torusBox_def, volume_pi_pi, ENNReal.toReal_prod]
      rfl
    have hlen : ∀ i, ε < volume.real (torusInterval (a i) (b i)) := fun i ↦ by
      rw [hprod] at hvol
      refine hvol.trans_le ?_
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      exact mul_le_of_le_one_right (volume_real_torusInterval_nonneg _ _)
        (Finset.prod_le_one₀ (fun j _ ↦ volume_real_torusInterval_nonneg _ _) fun j _ ↦
          volume_real_torusInterval_le_one
            (BracketingCover.mem_closedUnitCube_iff.mp ha j)
            (BracketingCover.mem_closedUnitCube_iff.mp hb j))
    have hex : ∀ i : Fin d, ∃ k : Fin m,
        (2 * (k : ℝ) + 1) / (2 * (m : ℝ)) ∈ torusInterval (a i) (b i) := fun i ↦
      exists_midpoint_mem_torusInterval hm
        (BracketingCover.mem_closedUnitCube_iff.mp ha i)
        (BracketingCover.mem_closedUnitCube_iff.mp hb i)
        (h2m_lt.trans (hlen i))
    choose k hk using hex
    exact ⟨fun i ↦ (2 * (k i : ℝ) + 1) / (2 * (m : ℝ)), mem_torusBox_iff.mpr hk,
      Finset.mem_coe.mpr (hmem k)⟩

/-- Inverse minimal cube dispersion $N(\varepsilon, d) = \min\{n \ge 1 : \mathrm{disp}^*(n, d) \le
\varepsilon\}$. -/
noncomputable def invMinDispersion (ε : ℝ) (d : ℕ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ minDispersion n d ≤ ε}

theorem invMinDispersion_def (ε : ℝ) (d : ℕ) :
    invMinDispersion ε d = sInf {n : ℕ | 1 ≤ n ∧ minDispersion n d ≤ ε} := by
  rfl

/-- Inverse minimal torus dispersion $\widetilde{N}(\varepsilon, d) = \min\{n \ge 1 :
\widetilde{\mathrm{disp}}^*(n, d) \le \varepsilon\}$. -/
noncomputable def torusInvMinDispersion (ε : ℝ) (d : ℕ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ torusMinDispersion n d ≤ ε}

theorem torusInvMinDispersion_def (ε : ℝ) (d : ℕ) :
    torusInvMinDispersion ε d = sInf {n : ℕ | 1 ≤ n ∧ torusMinDispersion n d ≤ ε} := by
  rfl

/-- For $\varepsilon > 0$, `1 ≤ invMinDispersion ε d`. -/
theorem one_le_invMinDispersion {d : ℕ} {ε : ℝ} (hε : 0 < ε) : 1 ≤ invMinDispersion ε d :=
  (Nat.sInf_mem (s := {n : ℕ | 1 ≤ n ∧ minDispersion n d ≤ ε})
    (exists_minDispersion_le_of_pos d hε)).1

/-- For $\varepsilon > 0$, `minDispersion (invMinDispersion ε d) d ≤ ε`. -/
theorem minDispersion_invMinDispersion_le {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    minDispersion (invMinDispersion ε d) d ≤ ε :=
  (Nat.sInf_mem (s := {n : ℕ | 1 ≤ n ∧ minDispersion n d ≤ ε})
    (exists_minDispersion_le_of_pos d hε)).2

/-- Any $n \ge 1$ satisfying `minDispersion n d ≤ ε` bounds `invMinDispersion ε d` from above. -/
theorem invMinDispersion_le {d n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (h : minDispersion n d ≤ ε) :
    invMinDispersion ε d ≤ n :=
  Nat.sInf_le ⟨hn, h⟩

/-- Galois-type equivalence between `invMinDispersion ε d ≤ n` and `minDispersion n d ≤ ε` for
$d \ge 1$, $\varepsilon > 0$, and $n \ge 1$. -/
theorem invMinDispersion_le_iff {d n : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hε : 0 < ε) (hn : 1 ≤ n) :
    invMinDispersion ε d ≤ n ↔ minDispersion n d ≤ ε :=
  ⟨fun h ↦ (minDispersion_anti hd h).trans (minDispersion_invMinDispersion_le hε),
    invMinDispersion_le hn⟩

/-- `invMinDispersion ε d` is antitone in $\varepsilon$ on $(0, \infty)$. -/
theorem invMinDispersion_anti {d : ℕ} {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    invMinDispersion ε₂ d ≤ invMinDispersion ε₁ d :=
  invMinDispersion_le (one_le_invMinDispersion hε₁)
    ((minDispersion_invMinDispersion_le hε₁).trans hε)

/-- Real-valued upper bound on `invMinDispersion ε d` from a finite point set $P \subseteq [0, 1]^d$
with $|P| \le B$ and `dispersion P ≤ ε`. -/
theorem cast_invMinDispersion_le_of_dispersion_le {d : ℕ} {ε B : ℝ} {P : Finset (Fin d → ℝ)}
    (hd : 1 ≤ d) (hε : 0 < ε) (hB : 1 ≤ B)
    (hP : (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d)
    (hcard : (P.card : ℝ) ≤ B) (hdisp : dispersion (P : Set (Fin d → ℝ)) ≤ ε) :
    (invMinDispersion ε d : ℝ) ≤ B := by
  let n : ℕ := max 1 P.card
  have hn_le : invMinDispersion ε d ≤ n :=
    (invMinDispersion_le_iff hd hε (le_max_left 1 P.card)).mpr
      ((minDispersion_le_of_card_le hd hP (le_max_right 1 P.card)).trans hdisp)
  have hcast : (n : ℝ) ≤ B := by
    simp only [n, Nat.cast_max, Nat.cast_one]
    exact max_le hB hcard
  exact (Nat.cast_le.mpr hn_le).trans hcast

/-- Upper bound on `invMinDispersion ε d` from an indexed point configuration
$X : \mathrm{Fin}\,M \to [0, 1]^d$ ($M \ge 1$) with `dispersion (Set.range X) ≤ ε`. -/
theorem invMinDispersion_le_of_range {d M : ℕ} {ε : ℝ} {X : Fin M → Fin d → ℝ}
    (hd : 1 ≤ d) (hε : 0 < ε) (hM : 1 ≤ M)
    (hX : ∀ k : Fin M, X k ∈ BracketingCover.closedUnitCube d)
    (hdisp : dispersion (Set.range X) ≤ ε) :
    invMinDispersion ε d ≤ M :=
  (invMinDispersion_le_iff hd hε hM).mpr ((minDispersion_le_of_range hd hX).trans hdisp)

/-- For $\varepsilon > 0$, `1 ≤ torusInvMinDispersion ε d`. -/
theorem one_le_torusInvMinDispersion {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    1 ≤ torusInvMinDispersion ε d :=
  (Nat.sInf_mem (s := {n : ℕ | 1 ≤ n ∧ torusMinDispersion n d ≤ ε})
    (exists_torusMinDispersion_le_of_pos d hε)).1

/-- For $\varepsilon > 0$, `torusMinDispersion (torusInvMinDispersion ε d) d ≤ ε`. -/
theorem torusMinDispersion_torusInvMinDispersion_le {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    torusMinDispersion (torusInvMinDispersion ε d) d ≤ ε :=
  (Nat.sInf_mem (s := {n : ℕ | 1 ≤ n ∧ torusMinDispersion n d ≤ ε})
    (exists_torusMinDispersion_le_of_pos d hε)).2

/-- Any $n \ge 1$ satisfying `torusMinDispersion n d ≤ ε` bounds `torusInvMinDispersion ε d` from
above. -/
theorem torusInvMinDispersion_le {d n : ℕ} {ε : ℝ} (hn : 1 ≤ n)
    (h : torusMinDispersion n d ≤ ε) :
    torusInvMinDispersion ε d ≤ n :=
  Nat.sInf_le ⟨hn, h⟩

/-- Galois-type equivalence between `torusInvMinDispersion ε d ≤ n` and
`torusMinDispersion n d ≤ ε` for $d \ge 1$, $\varepsilon > 0$, and $n \ge 1$. -/
theorem torusInvMinDispersion_le_iff {d n : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hε : 0 < ε) (hn : 1 ≤ n) :
    torusInvMinDispersion ε d ≤ n ↔ torusMinDispersion n d ≤ ε :=
  ⟨fun h ↦ (torusMinDispersion_anti hd h).trans (torusMinDispersion_torusInvMinDispersion_le hε),
    torusInvMinDispersion_le hn⟩

/-- `torusInvMinDispersion ε d` is antitone in $\varepsilon$ on $(0, \infty)$. -/
theorem torusInvMinDispersion_anti {d : ℕ} {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε : ε₁ ≤ ε₂) :
    torusInvMinDispersion ε₂ d ≤ torusInvMinDispersion ε₁ d :=
  torusInvMinDispersion_le (one_le_torusInvMinDispersion hε₁)
    ((torusMinDispersion_torusInvMinDispersion_le hε₁).trans hε)

/-- Real-valued upper bound on `torusInvMinDispersion ε d` from a finite point set
$P \subseteq [0, 1]^d$ with $|P| \le B$ and `torusDispersion P ≤ ε`. -/
theorem cast_torusInvMinDispersion_le_of_torusDispersion_le {d : ℕ} {ε B : ℝ}
    {P : Finset (Fin d → ℝ)} (hd : 1 ≤ d) (hε : 0 < ε) (hB : 1 ≤ B)
    (hP : (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d)
    (hcard : (P.card : ℝ) ≤ B) (hdisp : torusDispersion (P : Set (Fin d → ℝ)) ≤ ε) :
    (torusInvMinDispersion ε d : ℝ) ≤ B := by
  let n : ℕ := max 1 P.card
  have hn_le : torusInvMinDispersion ε d ≤ n :=
    (torusInvMinDispersion_le_iff hd hε (le_max_left 1 P.card)).mpr
      ((torusMinDispersion_le_of_card_le hd hP (le_max_right 1 P.card)).trans hdisp)
  have hcast : (n : ℝ) ≤ B := by
    simp only [n, Nat.cast_max, Nat.cast_one]
    exact max_le hB hcard
  exact (Nat.cast_le.mpr hn_le).trans hcast

/-- Upper bound on `torusInvMinDispersion ε d` from an indexed point configuration
$X : \mathrm{Fin}\,M \to [0, 1]^d$ ($M \ge 1$) with `torusDispersion (Set.range X) ≤ ε`. -/
theorem torusInvMinDispersion_le_of_range {d M : ℕ} {ε : ℝ} {X : Fin M → Fin d → ℝ}
    (hd : 1 ≤ d) (hε : 0 < ε) (hM : 1 ≤ M)
    (hX : ∀ k : Fin M, X k ∈ BracketingCover.closedUnitCube d)
    (hdisp : torusDispersion (Set.range X) ≤ ε) :
    torusInvMinDispersion ε d ≤ M :=
  (torusInvMinDispersion_le_iff hd hε hM).mpr ((torusMinDispersion_le_of_range hd hX).trans hdisp)

end Functionals

/-! ### 3. Finite $\delta$-Approximations and Benchmark / Contrast Theorems -/

section DeltaApproxAndBenchmarks

/-- Finite $\delta$-approximation $\mathcal{N} \subseteq \mathcal{R}_d$ for
$\mathcal{B}_d(\varepsilon)$: every $B \in \mathcal{B}_d(\varepsilon)$ contains some $B_0 \in
\mathcal{N}$ with $\lambda^d(B_0) \ge \delta$. -/
def IsDeltaApprox (d : ℕ) (ε δ : ℝ) (𝒩 : Finset (Set (Fin d → ℝ))) : Prop :=
  (∀ A ∈ 𝒩, A ∈ BracketingCover.unanchoredBoxes d) ∧
    ∀ B ∈ largeBoxes d ε, ∃ B₀ ∈ 𝒩, B₀ ⊆ B ∧ δ ≤ volume.real B₀

theorem isDeltaApprox_def (d : ℕ) (ε δ : ℝ) (𝒩 : Finset (Set (Fin d → ℝ))) :
    IsDeltaApprox d ε δ 𝒩 = ((∀ A ∈ 𝒩, A ∈ BracketingCover.unanchoredBoxes d) ∧
      ∀ B ∈ largeBoxes d ε, ∃ B₀ ∈ 𝒩, B₀ ⊆ B ∧ δ ≤ volume.real B₀) := by
  rfl

@[grind =]
theorem isDeltaApprox_iff {d : ℕ} {ε δ : ℝ} {𝒩 : Finset (Set (Fin d → ℝ))} :
    IsDeltaApprox d ε δ 𝒩 ↔ (∀ A ∈ 𝒩, A ∈ BracketingCover.unanchoredBoxes d) ∧
      ∀ B ∈ largeBoxes d ε, ∃ B₀ ∈ 𝒩, B₀ ⊆ B ∧ δ ≤ volume.real B₀ := by
  rfl

/-- Finite $\delta$-approximation $\widetilde{\mathcal{N}} \subseteq \widetilde{\mathcal{R}}_d$ for
$\widetilde{\mathcal{B}}_d(\varepsilon)$: every $B \in \widetilde{\mathcal{B}}_d(\varepsilon)$
contains some $B_0 \in \widetilde{\mathcal{N}}$ with $\lambda^d(B_0) \ge \delta$. -/
def IsTorusDeltaApprox (d : ℕ) (ε δ : ℝ) (𝒩 : Finset (Set (Fin d → ℝ))) : Prop :=
  (∀ A ∈ 𝒩, A ∈ torusBoxes d) ∧
    ∀ B ∈ torusLargeBoxes d ε, ∃ B₀ ∈ 𝒩, B₀ ⊆ B ∧ δ ≤ volume.real B₀

theorem isTorusDeltaApprox_def (d : ℕ) (ε δ : ℝ) (𝒩 : Finset (Set (Fin d → ℝ))) :
    IsTorusDeltaApprox d ε δ 𝒩 = ((∀ A ∈ 𝒩, A ∈ torusBoxes d) ∧
      ∀ B ∈ torusLargeBoxes d ε, ∃ B₀ ∈ 𝒩, B₀ ⊆ B ∧ δ ≤ volume.real B₀) := by
  rfl

@[grind =]
theorem isTorusDeltaApprox_iff {d : ℕ} {ε δ : ℝ} {𝒩 : Finset (Set (Fin d → ℝ))} :
    IsTorusDeltaApprox d ε δ 𝒩 ↔ (∀ A ∈ 𝒩, A ∈ torusBoxes d) ∧
      ∀ B ∈ torusLargeBoxes d ε, ∃ B₀ ∈ 𝒩, B₀ ⊆ B ∧ δ ≤ volume.real B₀ := by
  rfl

/-- For $\varepsilon \le 1$, any $\delta$-approximation for $\mathcal{B}_d(\varepsilon)$ is
nonempty. -/
theorem IsDeltaApprox.nonempty {d : ℕ} {ε δ : ℝ} {𝒩 : Finset (Set (Fin d → ℝ))}
    (h𝒩 : IsDeltaApprox d ε δ 𝒩) (hε : ε ≤ 1) : 𝒩.Nonempty := by
  rcases largeBoxes_nonempty (d := d) hε with ⟨B, hB⟩
  rcases h𝒩.2 B hB with ⟨B₀, hB₀, -⟩
  exact ⟨B₀, hB₀⟩

/-- For $\varepsilon \le 1$, any $\delta$-approximation for
$\widetilde{\mathcal{B}}_d(\varepsilon)$ is nonempty. -/
theorem IsTorusDeltaApprox.nonempty {d : ℕ} {ε δ : ℝ} {𝒩 : Finset (Set (Fin d → ℝ))}
    (h𝒩 : IsTorusDeltaApprox d ε δ 𝒩) (hε : ε ≤ 1) : 𝒩.Nonempty := by
  rcases torusLargeBoxes_nonempty (d := d) hε with ⟨B, hB⟩
  rcases h𝒩.2 B hB with ⟨B₀, hB₀, -⟩
  exact ⟨B₀, hB₀⟩

/-- Piercing every volume-$\ge \delta$ member of a $\delta$-approximation $\mathcal{N}$ for
$\mathcal{B}_d(\varepsilon)$ ($\varepsilon \ge 0$) forces `dispersion P ≤ ε`. -/
theorem dispersion_le_of_isDeltaApprox {d : ℕ} {ε δ : ℝ} {𝒩 : Finset (Set (Fin d → ℝ))}
    {P : Set (Fin d → ℝ)} (hε : 0 ≤ ε) (h𝒩 : IsDeltaApprox d ε δ 𝒩)
    (hpierce : ∀ A ∈ 𝒩, δ ≤ volume.real A → (A ∩ P).Nonempty) :
    dispersion P ≤ ε := by
  rw [dispersion_le_iff_nonempty_inter hε]
  intro B hB hlt
  rcases h𝒩.2 B ⟨hB, hlt.le⟩ with ⟨B₀, hB₀, hsub, hδ⟩
  exact (hpierce B₀ hB₀ hδ).mono (Set.inter_subset_inter_left P hsub)

/-- Piercing every volume-$\ge \delta$ member of a $\delta$-approximation $\widetilde{\mathcal{N}}$
for $\widetilde{\mathcal{B}}_d(\varepsilon)$ ($\varepsilon \ge 0$) forces
`torusDispersion P ≤ ε`. -/
theorem torusDispersion_le_of_isTorusDeltaApprox {d : ℕ} {ε δ : ℝ}
    {𝒩 : Finset (Set (Fin d → ℝ))} {P : Set (Fin d → ℝ)} (hε : 0 ≤ ε)
    (h𝒩 : IsTorusDeltaApprox d ε δ 𝒩)
    (hpierce : ∀ A ∈ 𝒩, δ ≤ volume.real A → (A ∩ P).Nonempty) :
    torusDispersion P ≤ ε := by
  rw [torusDispersion_le_iff_nonempty_inter hε]
  intro B hB hlt
  rcases h𝒩.2 B ⟨hB, hlt.le⟩ with ⟨B₀, hB₀, hsub, hδ⟩
  exact (hpierce B₀ hB₀ hδ).mono (Set.inter_subset_inter_left P hsub)

private lemma half_le_dispersion_singleton {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) :
    1 / 2 ≤ dispersion ({x} : Set (Fin d → ℝ)) := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  by_cases hx : 1 / 2 ≤ x i₀
  · let b : Fin d → ℝ := Function.update 1 i₀ (1 / 2)
    have hb_mem : b ∈ BracketingCover.closedUnitCube d :=
      BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; simp [b]; norm_num
        · simp [b, hi]
    have h0b : ∀ i, (0 : Fin d → ℝ) i ≤ b i := fun i ↦
      (BracketingCover.mem_closedUnitCube_iff.mp hb_mem i).1
    have hdisj : Disjoint (Discrepancy.axisBox 0 b) {x} :=
      Set.disjoint_singleton_right.mpr fun hmem ↦ by
        have hi₀ := (Discrepancy.mem_axisBox.mp hmem i₀).2
        simp only [b, Function.update_self] at hi₀
        linarith
    have hvol : volume.real (Discrepancy.axisBox 0 b) = 1 / 2 := by
      rw [Discrepancy.volume_real_axisBox h0b,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hrest : (∏ i ∈ Finset.univ.erase i₀, (b i - (0 : Fin d → ℝ) i)) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [b, Finset.ne_of_mem_erase hi]
      rw [hrest, mul_one]; simp [b]
    exact hvol ▸ volume_real_le_dispersion
      ⟨0, BracketingCover.zero_mem_closedUnitCube d, b, hb_mem, rfl⟩ hdisj
  · push Not at hx
    let a : Fin d → ℝ := Function.update 0 i₀ (1 / 2)
    have ha_mem : a ∈ BracketingCover.closedUnitCube d :=
      BracketingCover.mem_closedUnitCube_iff.mpr fun i ↦ by
        by_cases hi : i = i₀
        · subst hi; simp [a]; norm_num
        · simp [a, hi]
    have ha1 : ∀ i, a i ≤ (1 : Fin d → ℝ) i := fun i ↦
      (BracketingCover.mem_closedUnitCube_iff.mp ha_mem i).2
    have hdisj : Disjoint (Discrepancy.axisBox a 1) {x} :=
      Set.disjoint_singleton_right.mpr fun hmem ↦ by
        have hi₀ := (Discrepancy.mem_axisBox.mp hmem i₀).1
        simp only [a, Function.update_self] at hi₀
        linarith
    have hvol : volume.real (Discrepancy.axisBox a 1) = 1 / 2 := by
      rw [Discrepancy.volume_real_axisBox ha1,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      have hrest : (∏ i ∈ Finset.univ.erase i₀, ((1 : Fin d → ℝ) i - a i)) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by simp [a, Finset.ne_of_mem_erase hi]
      rw [hrest, mul_one]; simp [a]; norm_num
    exact hvol ▸ volume_real_le_dispersion
      ⟨a, ha_mem, 1, BracketingCover.one_mem_closedUnitCube d, rfl⟩ hdisj

/-- For $d \ge 1$, the single center point $(1/2, \dots, 1/2)$ has exact cube dispersion $1/2$. -/
theorem dispersion_singleton_half {d : ℕ} (hd : 1 ≤ d) :
    dispersion ({fun _ : Fin d ↦ (1 / 2 : ℝ)} : Set (Fin d → ℝ)) = 1 / 2 := by
  refine le_antisymm ?_ (half_le_dispersion_singleton hd _)
  rw [dispersion_le_iff (by positivity)]
  intro B hB hdisj
  rcases (mem_unanchoredBoxes_iff_le hd).mp hB with ⟨a, ha, b, hb, hab, rfl⟩
  have hnotMem : (fun _ : Fin d ↦ (1 / 2 : ℝ)) ∉ Discrepancy.axisBox a b :=
    Set.disjoint_singleton_right.mp hdisj
  rw [Discrepancy.mem_axisBox] at hnotMem
  push Not at hnotMem
  rcases hnotMem with ⟨i₀, hi₀⟩
  have hlen : b i₀ - a i₀ ≤ 1 / 2 := by
    rw [Set.mem_Ico, not_and_or, not_le, not_lt] at hi₀
    have ha₀ := (BracketingCover.mem_closedUnitCube_iff.mp ha i₀).1
    have hb₀ := (BracketingCover.mem_closedUnitCube_iff.mp hb i₀).2
    rcases hi₀ with hgt | hle <;> linarith
  rw [Discrepancy.volume_real_axisBox hab,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  refine (mul_le_of_le_one_right (sub_nonneg.mpr (hab i₀)) ?_).trans hlen
  refine Finset.prod_le_one₀ (fun j _ ↦ sub_nonneg.mpr (hab j)) fun j _ ↦ ?_
  linarith [(BracketingCover.mem_closedUnitCube_iff.mp ha j).1,
    (BracketingCover.mem_closedUnitCube_iff.mp hb j).2]

/-- Exact single-point minimal cube dispersion: for $d \ge 1$, `minDispersion 1 d = 1 / 2`. -/
theorem minDispersion_one {d : ℕ} (hd : 1 ≤ d) : minDispersion 1 d = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · let P : Finset (Fin d → ℝ) := {fun _ ↦ (1 / 2 : ℝ)}
    have hP : (P : Set (Fin d → ℝ)) ⊆ BracketingCover.closedUnitCube d := by
      simp only [P, Finset.coe_singleton, Set.singleton_subset_iff,
        BracketingCover.mem_closedUnitCube_iff]
      intro _; constructor <;> norm_num
    refine (minDispersion_le_of_mem hP (by simp [P])).trans_eq ?_
    simpa [P] using dispersion_singleton_half hd
  · rw [le_minDispersion_iff hd]
    intro P _ hcard
    rcases Finset.card_eq_one.mp hcard with ⟨x, rfl⟩
    simpa using half_le_dispersion_singleton hd x

/-- For $d \ge 1$ and $\varepsilon \ge 1/2$, `invMinDispersion ε d = 1`. -/
theorem invMinDispersion_eq_one_of_half_le {d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hε : 1 / 2 ≤ ε) :
    invMinDispersion ε d = 1 :=
  le_antisymm (invMinDispersion_le le_rfl ((minDispersion_one hd).le.trans hε))
    (one_le_invMinDispersion (by linarith))

/-- For $d \ge 1$ and $0 < \varepsilon < 1/2$, `2 ≤ invMinDispersion ε d`. -/
theorem two_le_invMinDispersion_of_lt_half {d : ℕ} {ε : ℝ} (hd : 1 ≤ d) (hε₀ : 0 < ε)
    (hε : ε < 1 / 2) : 2 ≤ invMinDispersion ε d := by
  by_contra hlt
  have hle1 : invMinDispersion ε d ≤ 1 := by omega
  have hdisp := (invMinDispersion_le_iff hd hε₀ le_rfl).mp hle1
  rw [minDispersion_one hd] at hdisp
  linarith

private lemma exists_avoiding_torusInterval {t η : ℝ} (hη₀ : 0 < η) :
    ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1,
      t ∉ torusInterval a b ∧ 1 - η ≤ volume.real (torusInterval a b) := by
  by_cases hint : 0 < t ∧ t < 1
  · set m := min (min t (1 - t)) η
    have hm_pos : 0 < m := lt_min (lt_min hint.1 (sub_pos.mpr hint.2)) hη₀
    have hm_t : m ≤ t := (min_le_left _ _).trans (min_le_left _ _)
    have hm_1t : m ≤ 1 - t := (min_le_left _ _).trans (min_le_right _ _)
    have hm_η : m ≤ η := min_le_right _ _
    set δ := m / 2
    have h2δ : 2 * δ = m := mul_div_cancel₀ m two_ne_zero
    have ha : t + δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hb : t - δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hba : t - δ < t + δ := by linarith
    refine ⟨t + δ, ha, t - δ, hb, ?_, ?_⟩
    · rw [torusInterval_of_gt hba]
      intro hmem
      exact hmem.2 ⟨by linarith, by linarith⟩
    · rw [volume_real_torusInterval ha hb]
      simp only [hba.not_gt, hba, ↓reduceIte]
      linarith
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
    · rw [torusInterval_of_lt zero_lt_one]
      exact hint
    · rw [volume_real_torusInterval ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩]
      simp only [zero_lt_one, ↓reduceIte]
      linarith

/-- Torus dimension barrier: whenever $n < d$, `torusMinDispersion n d = 1`. -/
theorem torusMinDispersion_eq_one_of_lt {n d : ℕ} (hnd : n < d) :
    torusMinDispersion n d = 1 := by
  have hd : 1 ≤ d := by omega
  refine le_antisymm (torusMinDispersion_le_one hd) ((le_torusMinDispersion_iff hd).mpr ?_)
  intro P _ hcard
  by_contra hlt
  push Not at hlt
  set v := torusDispersion (P : Set (Fin d → ℝ))
  have hv₀ : 0 ≤ v := torusDispersion_nonneg _
  set η := (1 - v) / (2 * (d : ℝ))
  have hη₀ : 0 < η := div_pos (sub_pos.mpr hlt) (by positivity)
  have hη₁ : η < 1 := by
    rw [div_lt_one (by positivity)]
    have hd_ge : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    linarith
  classical
  have hcard_le : Fintype.card P ≤ Fintype.card (Fin d) := by
    rw [Fintype.card_coe, Fintype.card_fin]; exact hcard ▸ hnd.le
  obtain ⟨φ⟩ := Function.Embedding.nonempty_of_card_le hcard_le
  have hex : ∀ i : Fin d, ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1,
      (∀ p : P, φ p = i → (p : Fin d → ℝ) i ∉ torusInterval a b) ∧
        1 - η ≤ volume.real (torusInterval a b) := fun i ↦ by
    by_cases hp : ∃ p : P, φ p = i
    · rcases hp with ⟨p₀, hp₀⟩
      obtain ⟨a, ha, b, hb, hnot, hvol⟩ :=
        exists_avoiding_torusInterval (t := (p₀ : Fin d → ℝ) i) hη₀
      refine ⟨a, ha, b, hb, fun p hp_eq ↦ ?_, hvol⟩
      have heq : p = p₀ := φ.injective (hp_eq.trans hp₀.symm)
      subst heq; exact hnot
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, 1, ⟨zero_le_one, le_rfl⟩,
        fun p hp_eq ↦ (hp ⟨p, hp_eq⟩).elim, ?_⟩
      rw [volume_real_torusInterval ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩]
      simp only [zero_lt_one, ↓reduceIte]; linarith
  choose a ha b hb havoid hvol_ge using hex
  have ha_cube : a ∈ BracketingCover.closedUnitCube d :=
    BracketingCover.mem_closedUnitCube_iff.mpr ha
  have hb_cube : b ∈ BracketingCover.closedUnitCube d :=
    BracketingCover.mem_closedUnitCube_iff.mpr hb
  have hdisj : Disjoint (torusBox a b) (P : Set (Fin d → ℝ)) :=
    Set.disjoint_right.mpr fun x hxP hxB ↦
      havoid (φ ⟨x, hxP⟩) ⟨x, hxP⟩ rfl (mem_torusBox_iff.mp hxB (φ ⟨x, hxP⟩))
  have hvol_le : volume.real (torusBox a b) ≤ v :=
    volume_real_le_torusDispersion ⟨a, ha_cube, b, hb_cube, rfl⟩ hdisj
  have hpow_le : (1 - η) ^ d ≤ volume.real (torusBox a b) := by
    have hprod : volume.real (torusBox a b) =
        ∏ i : Fin d, volume.real (torusInterval (a i) (b i)) := by
      rw [measureReal_def, torusBox_def, volume_pi_pi, ENNReal.toReal_prod]; rfl
    rw [hprod]
    calc (1 - η) ^ d = ∏ _ : Fin d, (1 - η) := by simp
      _ ≤ ∏ i : Fin d, volume.real (torusInterval (a i) (b i)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) (fun i _ ↦ hvol_ge i)
  have hbern : 1 - (d : ℝ) * η ≤ (1 - η) ^ d := by
    simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow (a := -η) (by linarith) d
  have hdη : (d : ℝ) * η = (1 - v) / 2 := by
    simp only [η]; field_simp
  linarith

/-- Linear dimension lower bound for inverse minimal torus dispersion: for every $d \in \mathbb{N}$
and $0 < \varepsilon < 1$, we have `d ≤ torusInvMinDispersion ε d`. -/
theorem le_torusInvMinDispersion_of_lt_one {d : ℕ} {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    d ≤ torusInvMinDispersion ε d := by
  by_contra hlt
  push Not at hlt
  have hle := torusMinDispersion_torusInvMinDispersion_le (d := d) hε₀
  rw [torusMinDispersion_eq_one_of_lt hlt] at hle
  linarith

end DeltaApproxAndBenchmarks

end PaperLib.NumberTheory.Dispersion
