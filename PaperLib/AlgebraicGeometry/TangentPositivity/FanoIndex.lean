module

public import PaperLib.AlgebraicGeometry.TangentPositivity.SplittingMultiset

/-!
# Kobayashi–Ochiai Minimal-Curve Index Bounds and Campana–Peternell Exterior Splitting

Rational-curve Fano index bounds along minimal unsplit rational curves together with explicit
exterior-power splitting decompositions and Campana–Peternell ampleness characterizations on the
projective-space tangent model $\tau^{+}_{n - 1}$ and the hyperquadric tangent model
$\tau_{n, n - 2}$:

1. **Kobayashi–Ochiai minimal-curve Fano index bounds and boundary characterizations**:
   - Given a curve intersection bound $m \cdot h \le d_{\mathrm{anti}} \le n + 1$ with positive
     Fano index $m \ge 1$ and polarization degree $h \ge 1$ (over both $\mathbb{N}$ along
     $\tau_{n, d}$ with $d + 1 \le n$ or Mori's `bendAndBreakDim n 0 2 (d + 2) ≤ 1`, and over
     $\mathbb{Z}$ for general curve intersection pairings), both $m \le n + 1$ and $h \le n + 1$
     hold (`fano_index_and_degree_le_of_minimal_curve`,
     `fano_index_and_degree_le_of_bendAndBreakDim_le_one`,
     `fano_index_and_degree_le_of_sum_minimalTangentSplitting`, `fano_index_and_degree_le_int`).
   - At maximal Fano index $m = n + 1$, one has $h = 1$, $d = n - 1$, $d + 2 = n + 1$, and
     $\tau_{n, d} = \tau^{+}_{n - 1}$ is ample (`fano_index_eq_succ_rigidity`,
     `fano_index_eq_succ_rigidity_of_bendAndBreakDim_le_one`, `fano_index_eq_succ_rigidity_int`).
   - At hyperquadric index $d + 2 = n h$: for $n \ge 2$, $h = 1$, $d = n - 2$, $d + 2 = n$, and
     $\tau_{n, d} = \tau_{n, n - 2} = \{2\} + \mathrm{rep}_{n - 2}(1) + \{0\}$
     (`hyperquadric_fano_index_rigidity`,
     `hyperquadric_fano_index_rigidity_of_bendAndBreakDim_le_one`,
     `hyperquadric_fano_index_rigidity_int`); at the boundary $n = 1$, $d = 0$, $h = 2$, and
     $\tau_{1, d} = \{2\}$, recovering the conic polarization $\mathcal{O}_{\mathbb{P}^1}(2)$
     (`conic_fano_index_rigidity`).
2. **Explicit exterior powers of $\tau^{+}_{n - 1}$ and $\tau_{n, n - 2}$ and Campana–Peternell
   exterior ampleness**:
   - For every $d \in \mathbb{N}$ and $p \ge 1$, Künneth decomposes $\bigwedge^p \tau^{+}_d =
     \mathrm{rep}_{\binom{d}{p - 1}}(p + 1) + \mathrm{rep}_{\binom{d}{p}}(p)$
     (`splittingExtPow_minimalTangentPosPart`). Specializing to $d = n - 1$ for $n \ge 1$ and
     $1 \le p \le n$ gives rank $\binom{n}{p}$, degree $\binom{n - 1}{p - 1}(n + 1)$, ampleness,
     and top exterior power $\bigwedge^n \tau^{+}_{n - 1} = \{n + 1\}$.
   - For $n \ge 2$, $\tau_{n, n - 2} = \tau^{+}_{n - 2} + \{0\}$ (`minimalTangentSplitting_sub_two`)
     is semipositive of rank $n$ and degree $n$ yet not ample, satisfies the Künneth identity
     $\bigwedge^p \tau_{n, n - 2} = \bigwedge^p \tau^{+}_{n - 2} +
     (\bigwedge^{p - 1} \tau^{+}_{n - 2})(0) = \bigwedge^p \tau^{+}_{n - 2} +
     \bigwedge^{p - 1} \tau^{+}_{n - 2}$ for all $p \ge 1$, and for $p \ge 2$ admits the exact
     three-term decomposition $\mathrm{rep}_{\binom{n - 2}{p - 1}}(p + 1) +
     \mathrm{rep}_{\binom{n - 2}{p - 2} + \binom{n - 2}{p}}(p) +
     \mathrm{rep}_{\binom{n - 2}{p - 1}}(p - 1)$
     (`splittingExtPow_minimalTangentSplitting_sub_two`),
     guarded against natural-subtraction clamping at $p = 1$ via
     `splittingExtPow_minimalTangentSplitting_sub_two_one`.
   - At $n = 2$, $\bigwedge^2 \tau_{2, 0} = \{2\}$ is ample; for $n \ge 3$ and $1 \le p \le n$,
     $\bigwedge^p \tau_{n, n - 2}$ is ample if and only if $2 \le p$
     (`isAmpleSplitting_splittingExtPow_minimalTangentSplitting_sub_two_iff`), with top exterior
     coincidence $\bigwedge^n \tau_{n, n - 2} = \{n\} = \bigwedge^n \mathrm{rep}_n(1)$
     (`splittingExtPow_self_minimalTangentSplitting_sub_two`,
     `splittingExtPow_self_minimalTangentSplitting_sub_two_eq_replicate`).

## Main declarations

- `fano_index_and_degree_le_of_minimal_curve`,
  `fano_index_and_degree_le_of_bendAndBreakDim_le_one`,
  `fano_index_and_degree_le_of_sum_minimalTangentSplitting`,
  `fano_index_and_degree_le_int`,
  `fano_index_eq_succ_rigidity`, `fano_index_eq_succ_rigidity_of_bendAndBreakDim_le_one`,
  `fano_index_eq_succ_rigidity_int`,
  `hyperquadric_fano_index_rigidity`, `hyperquadric_fano_index_rigidity_of_bendAndBreakDim_le_one`,
  `hyperquadric_fano_index_rigidity_int`, `conic_fano_index_rigidity`.
- `splittingExtPow_minimalTangentPosPart`, `splittingExtPow_minimalTangentPosPart_pred`,
  `card_splittingExtPow_minimalTangentPosPart_pred`,
  `sum_splittingExtPow_minimalTangentPosPart_pred`,
  `isAmpleSplitting_splittingExtPow_minimalTangentPosPart_pred`,
  `splittingExtPow_self_minimalTangentPosPart_pred`.
- `minimalTangentSplitting_sub_two`, `minimalTangentSplitting_sub_two_eq_add`,
  `splittingExtPow_minimalTangentSplitting_sub_two_eq_add_twist`,
  `splittingExtPow_minimalTangentSplitting_sub_two_eq_add`,
  `splittingExtPow_minimalTangentSplitting_sub_two_one`,
  `splittingExtPow_minimalTangentSplitting_sub_two`,
  `not_isAmpleSplitting_minimalTangentSplitting_sub_two`,
  `isSemipositiveSplitting_minimalTangentSplitting_sub_two`,
  `card_minimalTangentSplitting_sub_two`, `sum_minimalTangentSplitting_sub_two`,
  `splittingExtPow_two_minimalTangentSplitting_two_zero`,
  `isAmpleSplitting_splittingExtPow_two_minimalTangentSplitting_two_zero`,
  `isAmpleSplitting_splittingExtPow_minimalTangentSplitting_sub_two_iff`,
  `splittingExtPow_self_minimalTangentSplitting_sub_two`,
  `splittingExtPow_self_minimalTangentSplitting_sub_two_eq_replicate`.
-/

@[expose] public section

namespace AlgebraicGeometry

/-! ### Part 1: Kobayashi–Ochiai Minimal-Curve Fano Index Bounds and Boundary Rigidity -/

/-- **Minimal-rational-splitting decomposition at VMRT dimension $n - 2$.** For $n \ge 2$, the
hyperquadric minimal tangent splitting $\tau_{n, n - 2}$ decomposes as
$\tau^{+}_{n - 2} + \{0\}$. -/
theorem minimalTangentSplitting_sub_two {n : ℕ} (hn : 2 ≤ n) :
    minimalTangentSplitting n (n - 2) = minimalTangentPosPart (n - 2) + {0} := by
  rw [minimalTangentSplitting_def, minimalTangentPosPart_def,
    show n - 1 - (n - 2) = 1 by omega, Multiset.replicate_one]

/-- Explicit three-piece form $\tau_{n, n - 2} = \{2\} + \mathrm{rep}_{n - 2}(1) + \{0\}$ for
$n \ge 2$. -/
theorem minimalTangentSplitting_sub_two_eq_add {n : ℕ} (hn : 2 ≤ n) :
    minimalTangentSplitting n (n - 2) = {2} + Multiset.replicate (n - 2) 1 + {0} := by
  rw [minimalTangentSplitting_sub_two hn, minimalTangentPosPart_def]

/-- **Kobayashi–Ochiai Fano index and curve-degree bound over $\mathbb{Z}$.** If integers
$1 \le m$, $1 \le \mathrm{degH}$, and $\mathrm{degAnti}$ satisfy $m \cdot \mathrm{degH} \le
\mathrm{degAnti}$ and $\mathrm{degAnti} \le (n : \mathbb{Z}) + 1$, then $m \le (n : \mathbb{Z}) + 1$
and $\mathrm{degH} \le (n : \mathbb{Z}) + 1$. -/
theorem fano_index_and_degree_le_int {n : ℕ} {m degH degAnti : ℤ}
    (hm : 1 ≤ m) (hH : 1 ≤ degH) (hmul : m * degH ≤ degAnti) (hanti : degAnti ≤ (n : ℤ) + 1) :
    m ≤ (n : ℤ) + 1 ∧ degH ≤ (n : ℤ) + 1 := by
  have hm_le : m * 1 ≤ m * degH := mul_le_mul_of_nonneg_left hH (by omega)
  have hH_le : 1 * degH ≤ m * degH := mul_le_mul_of_nonneg_right hm (by omega)
  exact ⟨by linarith, by linarith⟩

/-- **Kobayashi–Ochiai Fano index and curve-degree bound along a minimal unsplit curve.** If
$d + 1 \le n$, $1 \le m$, $1 \le h$, and $m h \le d + 2$, then $m \le n + 1$ and $h \le n + 1$. -/
theorem fano_index_and_degree_le_of_minimal_curve {n d m h : ℕ}
    (hnd : d + 1 ≤ n) (hm : 1 ≤ m) (hh : 1 ≤ h) (hmul : m * h ≤ d + 2) :
    m ≤ n + 1 ∧ h ≤ n + 1 := by
  have hint := fano_index_and_degree_le_int (n := n) (m := m) (degH := h) (degAnti := (d : ℤ) + 2)
    (by exact_mod_cast hm) (by exact_mod_cast hh) (by exact_mod_cast hmul) (by omega)
  exact ⟨by exact_mod_cast hint.1, by exact_mod_cast hint.2⟩

/-- **Kobayashi–Ochiai Fano index bound in splitting-degree form.** If $d + 1 \le n$, $1 \le m$,
$1 \le h$, and $(m : \mathbb{Z}) \cdot h \le \deg(\tau_{n, d})$, then $m \le n + 1$ and
$h \le n + 1$. -/
theorem fano_index_and_degree_le_of_sum_minimalTangentSplitting {n d m h : ℕ}
    (hnd : d + 1 ≤ n) (hm : 1 ≤ m) (hh : 1 ≤ h)
    (hmul : (m : ℤ) * (h : ℤ) ≤ (minimalTangentSplitting n d).sum) :
    m ≤ n + 1 ∧ h ≤ n + 1 := by
  rw [sum_minimalTangentSplitting] at hmul
  exact fano_index_and_degree_le_of_minimal_curve hnd hm hh (by omega)

/-- **Kobayashi–Ochiai Fano index bound from Mori's `bendAndBreakDim` inequality.** If $1 \le n$,
$M(n, 0, 2, d + 2) \le 1$, $1 \le m$, $1 \le h$, and $m h \le d + 2$, then $m \le n + 1$ and
$h \le n + 1$. -/
theorem fano_index_and_degree_le_of_bendAndBreakDim_le_one {n d m h : ℕ}
    (hn : 1 ≤ n) (hbb : bendAndBreakDim n 0 2 ((d : ℤ) + 2) ≤ 1)
    (hm : 1 ≤ m) (hh : 1 ≤ h) (hmul : m * h ≤ d + 2) :
    m ≤ n + 1 ∧ h ≤ n + 1 :=
  fano_index_and_degree_le_of_minimal_curve
    (le_and_sum_minimalTangentSplitting_le_of_bendAndBreakDim_le_one hn hbb).1 hm hh hmul

/-- **Maximal Fano index curve-degree rigidity over $\mathbb{Z}$.** If $1 \le \mathrm{degH}$,
$((n : \mathbb{Z}) + 1) \cdot \mathrm{degH} \le \mathrm{degAnti}$, and
$\mathrm{degAnti} \le (n : \mathbb{Z}) + 1$, then $\mathrm{degH} = 1$ and
$\mathrm{degAnti} = (n : \mathbb{Z}) + 1$. -/
theorem fano_index_eq_succ_rigidity_int {n : ℕ} {degH degAnti : ℤ}
    (hH : 1 ≤ degH) (hmul : ((n : ℤ) + 1) * degH ≤ degAnti)
    (hanti : degAnti ≤ (n : ℤ) + 1) :
    degH = 1 ∧ degAnti = (n : ℤ) + 1 := by
  have hge : ((n : ℤ) + 1) * 1 ≤ ((n : ℤ) + 1) * degH :=
    mul_le_mul_of_nonneg_left hH (by omega)
  have hle : ((n : ℤ) + 1) * degH ≤ ((n : ℤ) + 1) * 1 := by linarith
  have hpos : (0 : ℤ) < (n : ℤ) + 1 := by omega
  have hH_le : degH ≤ 1 := le_of_mul_le_mul_left hle hpos
  have hH_eq : degH = 1 := le_antisymm hH_le hH
  exact ⟨hH_eq, by subst hH_eq; omega⟩

/-- **Projective-space maximal Fano index rigidity ($m = n + 1$).** If $1 \le n$, $d + 1 \le n$,
$1 \le h$, and $(n + 1) h \le d + 2$, then $h = 1$, $d = n - 1$, $d + 2 = n + 1$, and
$\tau_{n, d} = \tau^{+}_{n - 1}$ is ample. -/
theorem fano_index_eq_succ_rigidity {n d h : ℕ}
    (hn : 1 ≤ n) (hnd : d + 1 ≤ n) (hh : 1 ≤ h) (hmul : (n + 1) * h ≤ d + 2) :
    h = 1 ∧ d = n - 1 ∧ d + 2 = n + 1 ∧
      minimalTangentSplitting n d = minimalTangentPosPart (n - 1) ∧
      IsAmpleSplitting (minimalTangentSplitting n d) := by
  obtain ⟨h1, hd2⟩ := fano_index_eq_succ_rigidity_int (n := n) (degH := h) (degAnti := (d : ℤ) + 2)
    (by exact_mod_cast hh) (by exact_mod_cast hmul) (by omega)
  have hh_eq : h = 1 := by omega
  have hd_eq : d = n - 1 := by omega
  have hsplit : minimalTangentSplitting n d = minimalTangentPosPart (n - 1) := by
    subst hd_eq
    exact minimalTangentSplitting_eq_minimalTangentPosPart (by omega)
  exact ⟨hh_eq, hd_eq, by omega, hsplit, hsplit ▸ isAmpleSplitting_minimalTangentPosPart (n - 1)⟩

/-- **Projective-space maximal Fano index rigidity via `bendAndBreakDim`.** If $1 \le n$,
$M(n, 0, 2, d + 2) \le 1$, $1 \le h$, and $(n + 1) h \le d + 2$, then $h = 1$, $d = n - 1$,
$d + 2 = n + 1$, and $\tau_{n, d} = \tau^{+}_{n - 1}$ is ample. -/
theorem fano_index_eq_succ_rigidity_of_bendAndBreakDim_le_one {n d h : ℕ}
    (hn : 1 ≤ n) (hbb : bendAndBreakDim n 0 2 ((d : ℤ) + 2) ≤ 1)
    (hh : 1 ≤ h) (hmul : (n + 1) * h ≤ d + 2) :
    h = 1 ∧ d = n - 1 ∧ d + 2 = n + 1 ∧
      minimalTangentSplitting n d = minimalTangentPosPart (n - 1) ∧
      IsAmpleSplitting (minimalTangentSplitting n d) :=
  fano_index_eq_succ_rigidity hn
    (le_and_sum_minimalTangentSplitting_le_of_bendAndBreakDim_le_one hn hbb).1 hh hmul

/-- **Hyperquadric Fano index curve-degree rigidity over $\mathbb{Z}$.** If $2 \le n$,
$1 \le \mathrm{degH}$, $\mathrm{degAnti} = (n : \mathbb{Z}) \cdot \mathrm{degH}$, and
$\mathrm{degAnti} \le (n : \mathbb{Z}) + 1$, then $\mathrm{degH} = 1$ and
$\mathrm{degAnti} = (n : \mathbb{Z})$. -/
theorem hyperquadric_fano_index_rigidity_int {n : ℕ} {degH degAnti : ℤ}
    (hn : 2 ≤ n) (hH : 1 ≤ degH) (heq : degAnti = (n : ℤ) * degH)
    (hanti : degAnti ≤ (n : ℤ) + 1) :
    degH = 1 ∧ degAnti = (n : ℤ) := by
  have hlt2 : degH < 2 := by
    by_contra hge2
    have h2 : (n : ℤ) * 2 ≤ (n : ℤ) * degH :=
      mul_le_mul_of_nonneg_left (by omega : (2 : ℤ) ≤ degH) (by omega)
    omega
  have hH_eq : degH = 1 := by omega
  exact ⟨hH_eq, by subst hH_eq; omega⟩

/-- **Hyperquadric Fano index rigidity ($d + 2 = n h$, $n \ge 2$).** When $2 \le n$, $d + 1 \le n$,
$1 \le h$, and $d + 2 = n h$, one has $h = 1$, $d = n - 2$, $d + 2 = n$, and
$\tau_{n, d} = \tau_{n, n - 2} = \{2\} + \mathrm{rep}_{n - 2}(1) + \{0\}$. -/
theorem hyperquadric_fano_index_rigidity {n d h : ℕ}
    (hn : 2 ≤ n) (hnd : d + 1 ≤ n) (hh : 1 ≤ h) (heq : d + 2 = n * h) :
    h = 1 ∧ d = n - 2 ∧ d + 2 = n ∧
      minimalTangentSplitting n d = minimalTangentSplitting n (n - 2) ∧
      minimalTangentSplitting n d = {2} + Multiset.replicate (n - 2) 1 + {0} := by
  obtain ⟨h1, hd2⟩ := hyperquadric_fano_index_rigidity_int hn (degH := h) (degAnti := (d : ℤ) + 2)
    (by exact_mod_cast hh) (by exact_mod_cast heq) (by omega)
  have hh_eq : h = 1 := by omega
  have hd_eq : d = n - 2 := by omega
  refine ⟨hh_eq, hd_eq, by omega, hd_eq ▸ rfl, ?_⟩
  rw [hd_eq, minimalTangentSplitting_sub_two_eq_add hn]

/-- **Hyperquadric Fano index rigidity via `bendAndBreakDim`.** When $2 \le n$,
$M(n, 0, 2, d + 2) \le 1$, $1 \le h$, and $d + 2 = n h$, one has $h = 1$, $d = n - 2$,
$d + 2 = n$, and $\tau_{n, d} = \tau_{n, n - 2} = \{2\} + \mathrm{rep}_{n - 2}(1) + \{0\}$. -/
theorem hyperquadric_fano_index_rigidity_of_bendAndBreakDim_le_one {n d h : ℕ}
    (hn : 2 ≤ n) (hbb : bendAndBreakDim n 0 2 ((d : ℤ) + 2) ≤ 1)
    (hh : 1 ≤ h) (heq : d + 2 = n * h) :
    h = 1 ∧ d = n - 2 ∧ d + 2 = n ∧
      minimalTangentSplitting n d = minimalTangentSplitting n (n - 2) ∧
      minimalTangentSplitting n d = {2} + Multiset.replicate (n - 2) 1 + {0} :=
  hyperquadric_fano_index_rigidity hn
    (le_and_sum_minimalTangentSplitting_le_of_bendAndBreakDim_le_one (by omega) hbb).1 hh heq

/-- **Boundary conic polarization at $n = 1$ ($d + 2 = 1 \cdot h$).** When $d + 1 \le 1$ and
$d + 2 = 1 \cdot h$, one has $d = 0$, $h = 2$, and $\tau_{1, d} = \{2\}$, recovering the conic
polarization $\mathcal{O}_{\mathbb{P}^1}(2)$. -/
theorem conic_fano_index_rigidity {d h : ℕ} (hd : d + 1 ≤ 1) (heq : d + 2 = 1 * h) :
    d = 0 ∧ h = 2 ∧ minimalTangentSplitting 1 d = {2} := by
  have hd0 : d = 0 := by omega
  have hh2 : h = 2 := by omega
  refine ⟨hd0, hh2, ?_⟩
  rw [hd0, minimalTangentSplitting_eq_minimalTangentPosPart (by decide), minimalTangentPosPart_def,
    Multiset.replicate_zero, add_zero]

/-! ### Part 2: Exterior Powers of $\tau^{+}_{n - 1}$ and $\tau_{n, n - 2}$ and Ampleness -/

/-- **Explicit exterior power of $\tau^{+}_d$.** For every $d \in \mathbb{N}$ and $1 \le p$,
$\bigwedge^p \tau^{+}_d = \mathrm{rep}_{\binom{d}{p - 1}}(p + 1) +
\mathrm{rep}_{\binom{d}{p}}(p)$. -/
theorem splittingExtPow_minimalTangentPosPart (d : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    splittingExtPow p (minimalTangentPosPart d) =
      Multiset.replicate (d.choose (p - 1)) ((p : ℤ) + 1) +
        Multiset.replicate (d.choose p) (p : ℤ) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_comm 1 q, Nat.add_sub_cancel, minimalTangentPosPart_def, splittingExtPow_add,
    Finset.sum_range_succ', Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range q,
      splittingTensor (splittingExtPow (k + 2) ({2} : Multiset ℤ))
        (splittingExtPow (q + 1 - (k + 2)) (Multiset.replicate d 1)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [splittingExtPow_of_card_lt (by simp), splittingTensor_zero_left]
  rw [hrest, zero_add]
  simp only [Nat.zero_add, Nat.sub_zero, Nat.succ_sub_succ_eq_sub, splittingExtPow_zero,
    splittingExtPow_one, splittingTensor_singleton_left, splittingExtPow_replicate, mul_one,
    splittingTwist_replicate, add_zero]
  have hq : (q : ℤ) + 2 = ((q + 1 : ℕ) : ℤ) + 1 := by push_cast; ring
  rw [hq]

/-- **Explicit exterior power of the projective-space tangent model $\tau_{n, n - 1} =
\tau^{+}_{n - 1}$.** For $1 \le n$ and $1 \le p$, both $\bigwedge^p \tau_{n, n - 1}$ and
$\bigwedge^p \tau^{+}_{n - 1}$ equal $\mathrm{rep}_{\binom{n - 1}{p - 1}}(p + 1) +
\mathrm{rep}_{\binom{n - 1}{p}}(p)$. -/
theorem splittingExtPow_minimalTangentPosPart_pred {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    splittingExtPow p (minimalTangentPosPart (n - 1)) =
      Multiset.replicate ((n - 1).choose (p - 1)) ((p : ℤ) + 1) +
        Multiset.replicate ((n - 1).choose p) (p : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 1 k, Nat.add_sub_cancel]
  exact splittingExtPow_minimalTangentPosPart k hp

/-- Rank $\mathrm{rk}(\bigwedge^p \tau^{+}_{n - 1}) = \binom{n}{p}$ for $1 \le n$. -/
theorem card_splittingExtPow_minimalTangentPosPart_pred {n p : ℕ} (hn : 1 ≤ n) :
    (splittingExtPow p (minimalTangentPosPart (n - 1))).card = n.choose p := by
  rw [card_splittingExtPow, card_minimalTangentPosPart, Nat.sub_add_cancel hn]

/-- Degree $\deg(\bigwedge^p \tau^{+}_{n - 1}) = \binom{n - 1}{p - 1}(n + 1)$ for $1 \le n$ and
$1 \le p$. -/
theorem sum_splittingExtPow_minimalTangentPosPart_pred {n p : ℕ} (hn : 1 ≤ n) (hp : 1 ≤ p) :
    (splittingExtPow p (minimalTangentPosPart (n - 1))).sum =
      ((n - 1).choose (p - 1) : ℤ) * ((n : ℤ) + 1) := by
  rw [sum_splittingExtPow hp, card_minimalTangentPosPart, Nat.add_sub_cancel,
    sum_minimalTangentPosPart]
  have hn' : ((n - 1 : ℕ) : ℤ) + 2 = (n : ℤ) + 1 := by omega
  rw [hn']

/-- Ampleness of $\bigwedge^p \tau^{+}_{n - 1}$ for $1 \le p$. -/
theorem isAmpleSplitting_splittingExtPow_minimalTangentPosPart_pred (n : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    IsAmpleSplitting (splittingExtPow p (minimalTangentPosPart (n - 1))) :=
  (isAmpleSplitting_minimalTangentPosPart (n - 1)).splittingExtPow hp

/-- Top exterior power $\bigwedge^n \tau^{+}_{n - 1} = \{n + 1\}$ for $1 \le n$. -/
theorem splittingExtPow_self_minimalTangentPosPart_pred {n : ℕ} (hn : 1 ≤ n) :
    splittingExtPow n (minimalTangentPosPart (n - 1)) = {(n : ℤ) + 1} := by
  have htop := splittingExtPow_card (minimalTangentPosPart (n - 1))
  rw [card_minimalTangentPosPart, Nat.sub_add_cancel hn, sum_minimalTangentPosPart] at htop
  exact htop.trans (congrArg (fun x : ℤ ↦ ({x} : Multiset ℤ)) (by omega))

/-- **Künneth decomposition of $\bigwedge^p \tau_{n, n - 2}$ with explicit $0$-twist.** For
$2 \le n$ and $1 \le p$, $\bigwedge^p \tau_{n, n - 2} = \bigwedge^p \tau^{+}_{n - 2} +
(\bigwedge^{p - 1} \tau^{+}_{n - 2})(0)$. -/
theorem splittingExtPow_minimalTangentSplitting_sub_two_eq_add_twist {n p : ℕ}
    (hn : 2 ≤ n) (hp : 1 ≤ p) :
    splittingExtPow p (minimalTangentSplitting n (n - 2)) =
      splittingExtPow p (minimalTangentPosPart (n - 2)) +
        splittingTwist 0 (splittingExtPow (p - 1) (minimalTangentPosPart (n - 2))) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hp
  rw [Nat.add_comm 1 q, Nat.add_sub_cancel, minimalTangentSplitting_sub_two hn,
    add_comm (minimalTangentPosPart (n - 2)) {0}, Multiset.singleton_add, splittingExtPow_cons]

/-- **Simplified Künneth decomposition of $\bigwedge^p \tau_{n, n - 2}$.** For $2 \le n$ and
$1 \le p$, $\bigwedge^p \tau_{n, n - 2} = \bigwedge^p \tau^{+}_{n - 2} +
\bigwedge^{p - 1} \tau^{+}_{n - 2}$. -/
theorem splittingExtPow_minimalTangentSplitting_sub_two_eq_add {n p : ℕ}
    (hn : 2 ≤ n) (hp : 1 ≤ p) :
    splittingExtPow p (minimalTangentSplitting n (n - 2)) =
      splittingExtPow p (minimalTangentPosPart (n - 2)) +
        splittingExtPow (p - 1) (minimalTangentPosPart (n - 2)) := by
  rw [splittingExtPow_minimalTangentSplitting_sub_two_eq_add_twist hn hp, splittingTwist_zero]

/-- **First exterior power of the hyperquadric tangent model $\tau_{n, n - 2}$.** For $2 \le n$,
$\bigwedge^1 \tau_{n, n - 2} = \{2\} + \mathrm{rep}_{n - 2}(1) + \{0\}$ (avoiding
$\mathbb{N}$-subtraction clamping in $\binom{n - 2}{p - 2}$ at $p = 1$). -/
theorem splittingExtPow_minimalTangentSplitting_sub_two_one {n : ℕ} (hn : 2 ≤ n) :
    splittingExtPow 1 (minimalTangentSplitting n (n - 2)) =
      {2} + Multiset.replicate (n - 2) 1 + {0} := by
  rw [splittingExtPow_one, minimalTangentSplitting_sub_two_eq_add hn]

/-- **Campana–Peternell explicit exterior power of $\tau_{n, n - 2}$ ($p \ge 2$).** For $2 \le n$
and $2 \le p$, $\bigwedge^p \tau_{n, n - 2} = \mathrm{rep}_{\binom{n - 2}{p - 1}}(p + 1) +
\mathrm{rep}_{\binom{n - 2}{p - 2} + \binom{n - 2}{p}}(p) +
\mathrm{rep}_{\binom{n - 2}{p - 1}}(p - 1)$. -/
theorem splittingExtPow_minimalTangentSplitting_sub_two {n p : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) :
    splittingExtPow p (minimalTangentSplitting n (n - 2)) =
      Multiset.replicate ((n - 2).choose (p - 1)) ((p : ℤ) + 1) +
        Multiset.replicate ((n - 2).choose (p - 2) + (n - 2).choose p) (p : ℤ) +
        Multiset.replicate ((n - 2).choose (p - 1)) ((p : ℤ) - 1) := by
  rw [splittingExtPow_minimalTangentSplitting_sub_two_eq_add hn (by omega),
    splittingExtPow_minimalTangentPosPart (n - 2) (by omega : 1 ≤ p),
    splittingExtPow_minimalTangentPosPart (n - 2) (by omega : 1 ≤ p - 1),
    show p - 1 - 1 = p - 2 by omega,
    show ((p - 1 : ℕ) : ℤ) + 1 = (p : ℤ) by omega,
    show ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 by omega]
  have hmid : Multiset.replicate ((n - 2).choose p) (p : ℤ) +
      Multiset.replicate ((n - 2).choose (p - 2)) (p : ℤ) =
      Multiset.replicate ((n - 2).choose (p - 2) + (n - 2).choose p) (p : ℤ) := by
    rw [← Multiset.replicate_add, add_comm]
  calc
    Multiset.replicate ((n - 2).choose (p - 1)) ((p : ℤ) + 1) +
        Multiset.replicate ((n - 2).choose p) (p : ℤ) +
        (Multiset.replicate ((n - 2).choose (p - 2)) (p : ℤ) +
          Multiset.replicate ((n - 2).choose (p - 1)) ((p : ℤ) - 1))
      = Multiset.replicate ((n - 2).choose (p - 1)) ((p : ℤ) + 1) +
          (Multiset.replicate ((n - 2).choose p) (p : ℤ) +
            Multiset.replicate ((n - 2).choose (p - 2)) (p : ℤ)) +
          Multiset.replicate ((n - 2).choose (p - 1)) ((p : ℤ) - 1) := by ac_rfl
    _ = Multiset.replicate ((n - 2).choose (p - 1)) ((p : ℤ) + 1) +
          Multiset.replicate ((n - 2).choose (p - 2) + (n - 2).choose p) (p : ℤ) +
          Multiset.replicate ((n - 2).choose (p - 1)) ((p : ℤ) - 1) := by rw [hmid]

/-- For $2 \le n$, $\tau_{n, n - 2}$ is not ample (since $0 \in \tau_{n, n - 2}$). -/
theorem not_isAmpleSplitting_minimalTangentSplitting_sub_two {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsAmpleSplitting (minimalTangentSplitting n (n - 2)) := by
  rw [isAmpleSplitting_minimalTangentSplitting_iff]; omega

/-- For every $n$, $\tau_{n, n - 2}$ is semipositive. -/
theorem isSemipositiveSplitting_minimalTangentSplitting_sub_two (n : ℕ) :
    IsSemipositiveSplitting (minimalTangentSplitting n (n - 2)) :=
  isSemipositiveSplitting_minimalTangentSplitting n (n - 2)

/-- For $2 \le n$, $\tau_{n, n - 2}$ has rank $n$. -/
theorem card_minimalTangentSplitting_sub_two {n : ℕ} (hn : 2 ≤ n) :
    (minimalTangentSplitting n (n - 2)).card = n :=
  card_minimalTangentSplitting (by omega)

/-- For $2 \le n$, $\tau_{n, n - 2}$ has degree $n$. -/
theorem sum_minimalTangentSplitting_sub_two {n : ℕ} (hn : 2 ≤ n) :
    (minimalTangentSplitting n (n - 2)).sum = (n : ℤ) := by
  rw [sum_minimalTangentSplitting]; omega

/-- Top exterior power $\bigwedge^n \tau_{n, n - 2} = \{n\}$ for $2 \le n$. -/
theorem splittingExtPow_self_minimalTangentSplitting_sub_two {n : ℕ} (hn : 2 ≤ n) :
    splittingExtPow n (minimalTangentSplitting n (n - 2)) = {(n : ℤ)} := by
  have htop := splittingExtPow_card (minimalTangentSplitting n (n - 2))
  rw [card_minimalTangentSplitting_sub_two hn, sum_minimalTangentSplitting_sub_two hn] at htop
  exact htop

/-- Top exterior coincidence $\bigwedge^n \tau_{n, n - 2} = \bigwedge^n \mathrm{rep}_n(1)$ for
$2 \le n$. -/
theorem splittingExtPow_self_minimalTangentSplitting_sub_two_eq_replicate {n : ℕ} (hn : 2 ≤ n) :
    splittingExtPow n (minimalTangentSplitting n (n - 2)) =
      splittingExtPow n (Multiset.replicate n 1) := by
  rw [splittingExtPow_self_minimalTangentSplitting_sub_two hn, splittingExtPow_replicate,
    Nat.choose_self, mul_one, Multiset.replicate_one]

/-- On a quadric surface ($n = 2$), $\bigwedge^2 \tau_{2, 0} = \{2\}$. -/
theorem splittingExtPow_two_minimalTangentSplitting_two_zero :
    splittingExtPow 2 (minimalTangentSplitting 2 0) = {2} :=
  splittingExtPow_self_minimalTangentSplitting_sub_two (n := 2) (by decide)

/-- On a quadric surface ($n = 2$), $\bigwedge^2 \tau_{2, 0}$ is ample. -/
theorem isAmpleSplitting_splittingExtPow_two_minimalTangentSplitting_two_zero :
    IsAmpleSplitting (splittingExtPow 2 (minimalTangentSplitting 2 0)) := by
  rw [splittingExtPow_two_minimalTangentSplitting_two_zero, isAmpleSplitting_singleton_iff]
  decide

/-- **Campana–Peternell exterior ampleness criterion on $\tau_{n, n - 2}$.** For $2 \le n$ and
$1 \le p$, $\bigwedge^p \tau_{n, n - 2}$ is ample if and only if $2 \le p$ (in particular, for
$3 \le n$ and $1 \le p \le n$, ampleness holds precisely in the range $2 \le p \le n$). -/
theorem isAmpleSplitting_splittingExtPow_minimalTangentSplitting_sub_two_iff {n p : ℕ}
    (hn : 2 ≤ n) (hp : 1 ≤ p) :
    IsAmpleSplitting (splittingExtPow p (minimalTangentSplitting n (n - 2))) ↔ 2 ≤ p := by
  refine ⟨fun hamp ↦ ?_, fun hp2 ↦ ?_⟩
  · by_contra hlt2
    have hp1 : p = 1 := by omega
    subst hp1
    rw [splittingExtPow_one] at hamp
    exact not_isAmpleSplitting_minimalTangentSplitting_sub_two hn hamp
  · rw [splittingExtPow_minimalTangentSplitting_sub_two_eq_add hn hp, isAmpleSplitting_add_iff]
    exact ⟨(isAmpleSplitting_minimalTangentPosPart (n - 2)).splittingExtPow hp,
      (isAmpleSplitting_minimalTangentPosPart (n - 2)).splittingExtPow (by omega)⟩

end AlgebraicGeometry
