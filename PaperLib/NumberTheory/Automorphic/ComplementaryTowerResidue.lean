module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Complementary Hermitian Witt Towers and Boundary Eisenstein Residues

Combinatorial, algebraic, and analytic building blocks motivated by the Ichino–Yamana
complementary Hermitian Witt-tower residue formula at $s_0 = (m - r) / 2$ ($r \ge 2$,
$r < m \le 2r$):
- Combinatorial Witt-tower parameter quadruples $(p_0, q_0, k, k') \in \mathbb{N}^4$, signature
  differences, involutive discriminant cosets in $F^\times / N$, and unit-normalized geometric
  and dominant-cone weight series modeling local rank-$1$ and rank-$2$ spherical shells.
- Weil convergence margins $\delta_{\mathrm{Weil}}(r, m') = r - m'$, discrete $p$-series
  majorants, piecewise Tamagawa calibration constants, abstract Bochner integrals, compact-group
  averaging operators (including group-action idempotence), and equivariant linear section maps
  for group representations.
- Exact rational and complex calculus of the degree-$2r$ Weyl-symmetric Capelli polynomial
  $P_r(s)$, its closed-form nonzero derivative $P_r'(s_0)$, explicit nonzero rational constants
  $c_{m, r} \in \mathbb{Q}^\times$, and abstract punctured-limit residue matching.
- Universal rank bounds $\mathrm{rank}(X^{\mathrm{H}} T' X) \le m'$ on Hermitian moment fibers
  and boundary $m = 2r$ constant-integrand specialization.

Motivated by A. Ichino (2004), *A regularized Siegel–Weil formula for unitary groups*,
Math. Z. 247, 241–277 (Thms. 1.1 and 4.1) and S. Yamana (2011), *On the Siegel–Weil formula:
the case of singular forms*, Compositio Math. 147, 1003–1021 (Thms. 2.1 and 2.2).
-/

@[expose] public section

open MeasureTheory Filter Finset Complex Matrix
open scoped BigOperators Topology

namespace NumberTheory.Automorphic.ComplementaryTowerResidue

/-! ### Subsection 1: Witt-Tower Parameters, Discriminant Cosets, and Shell Weights -/

/-- Combinatorial parameter quadruple $(p_0, q_0, k, k') \in \mathbb{N}^4$ modeling a complementary
Hermitian Witt-tower pair with anisotropic kernel signature $(p_0, q_0)$ and Witt indices
$k, k'$. -/
structure WittTowerPair where
  /-- Positive inertia index $p_0$ of the anisotropic Hermitian kernel $V_0$. -/
  anisoPos : ℕ
  /-- Negative inertia index $q_0$ of the anisotropic Hermitian kernel $V_0$. -/
  anisoNeg : ℕ
  /-- Witt hyperbolic index $k$ of the primary Hermitian partner $V = V_0 \oplus \mathbb{H}^k$. -/
  primaryWitt : ℕ
  /-- Witt hyperbolic index $k'$ of the complementary partner $V' = V_0 \oplus \mathbb{H}^{k'}$. -/
  compWitt : ℕ

/-- Componentwise extensionality for `WittTowerPair`. -/
@[scoped ext] theorem WittTowerPair.ext {W₁ W₂ : WittTowerPair}
    (hp₀ : W₁.anisoPos = W₂.anisoPos) (hq₀ : W₁.anisoNeg = W₂.anisoNeg)
    (hk : W₁.primaryWitt = W₂.primaryWitt) (hk' : W₁.compWitt = W₂.compWitt) : W₁ = W₂ := by
  cases W₁
  cases W₂
  subst hp₀ hq₀ hk hk'
  rfl

/-- Anisotropic kernel dimension $m_0 = p_0 + q_0$. -/
def WittTowerPair.anisoDim (W : WittTowerPair) : ℕ := W.anisoPos + W.anisoNeg
/-- Positive inertia index $p = p_0 + k$ of $V$. -/
def WittTowerPair.primaryPos (W : WittTowerPair) : ℕ := W.anisoPos + W.primaryWitt
/-- Negative inertia index $q = q_0 + k$ of $V$. -/
def WittTowerPair.primaryNeg (W : WittTowerPair) : ℕ := W.anisoNeg + W.primaryWitt
/-- Primary Hermitian dimension $m = m_0 + 2k$. -/
def WittTowerPair.primaryDim (W : WittTowerPair) : ℕ := W.anisoDim + 2 * W.primaryWitt
/-- Relative split rank $\min(p, q)$ of $U(V)$. -/
def WittTowerPair.primarySplitRank (W : WittTowerPair) : ℕ := min W.primaryPos W.primaryNeg
/-- Positive inertia index $p' = p_0 + k'$ of $V'$. -/
def WittTowerPair.compPos (W : WittTowerPair) : ℕ := W.anisoPos + W.compWitt
/-- Negative inertia index $q' = q_0 + k'$ of $V'$. -/
def WittTowerPair.compNeg (W : WittTowerPair) : ℕ := W.anisoNeg + W.compWitt
/-- Complementary Hermitian dimension $m' = m_0 + 2k'$. -/
def WittTowerPair.compDim (W : WittTowerPair) : ℕ := W.anisoDim + 2 * W.compWitt
/-- Relative split rank $\min(p', q')$ of $U(V')$. -/
def WittTowerPair.compSplitRank (W : WittTowerPair) : ℕ := min W.compPos W.compNeg
/-- Siegel genus $r = m_0 + k + k'$ of quasi-split $U(r, r)$. -/
def WittTowerPair.siegelGenus (W : WittTowerPair) : ℕ :=
  W.anisoDim + W.primaryWitt + W.compWitt
/-- Ichino–Yamana boundary regime $r(W) \ge 2$ and $k' < k$. -/
def IsBoundaryWittPair (W : WittTowerPair) : Prop :=
  2 ≤ W.siegelGenus ∧ W.compWitt < W.primaryWitt

/-- Guarded positive natural difference $d = a - b > 0$. -/
def posSub (a b : ℕ) (h : b < a) : { d : ℕ // 0 < d ∧ b + d = a } :=
  ⟨a - b, Nat.sub_pos_of_lt h, Nat.add_sub_of_le h.le⟩
/-- Guarded nonnegative natural difference $d = a - b$. -/
def nonnegSub (a b : ℕ) (h : b ≤ a) : { d : ℕ // b + d = a } :=
  ⟨a - b, Nat.add_sub_of_le h⟩
/-- Guarded complementary dimension $m' = 2r - m$ for $m \le 2r$. -/
def complementaryDimSub (r m : ℕ) (hm : m ≤ 2 * r) : { m' : ℕ // m + m' = 2 * r } :=
  nonnegSub (2 * r) m hm
/-- Critical point $s_0(r, m) = ((m : \mathbb{R}) - r) / 2$. -/
noncomputable def siegelCriticalPoint (r m : ℕ) : ℝ := ((m : ℝ) - (r : ℝ)) / 2

/-- Guarded positive difference value `(posSub a b h).1 = a - b`. -/
@[scoped simp] theorem posSub_val {a b : ℕ} (h : b < a) : (posSub a b h).1 = a - b := rfl

/-- Explicit real-quotient formula for `siegelCriticalPoint`. -/
@[scoped simp] theorem siegelCriticalPoint_eq_div (r m : ℕ) :
    siegelCriticalPoint r m = ((m : ℝ) - (r : ℝ)) / 2 := rfl

/-- Dimension sum $m(W) + m'(W) = 2r(W)$. -/
@[scoped simp] theorem primaryDim_add_compDim (W : WittTowerPair) :
    W.primaryDim + W.compDim = 2 * W.siegelGenus := by
  dsimp [WittTowerPair.primaryDim, WittTowerPair.compDim, WittTowerPair.siegelGenus]
  omega

/-- Upper bound $m(W) \le 2r(W)$. -/
theorem primaryDim_le_two_genus (W : WittTowerPair) :
    W.primaryDim ≤ 2 * W.siegelGenus := by
  have h := primaryDim_add_compDim W
  omega

/-- Exact identity $m'(W) = 2r(W) - m(W)$. -/
@[scoped simp] theorem compDim_eq_two_genus_sub (W : WittTowerPair) :
    W.compDim = 2 * W.siegelGenus - W.primaryDim := by
  have h := primaryDim_add_compDim W
  omega

/-- Guarded complementary involution $2r - (2r - m) = m$. -/
theorem complementary_involution {r m : ℕ} (hm : m ≤ 2 * r) :
    (complementaryDimSub r m hm).1 = 2 * r - m ∧
      m + (2 * r - m) = 2 * r ∧
      2 * r - m ≤ 2 * r ∧
      2 * r - (2 * r - m) = m := by
  have hsum : m + (2 * r - m) = 2 * r := (complementaryDimSub r m hm).2
  exact ⟨rfl, hsum, by omega, by omega⟩

/-- Boundary inequalities $2 \le r < m \le 2r$, $m' < r$, and $m_0 \le m'$. -/
theorem boundary_witt_dims {W : WittTowerPair} (hW : IsBoundaryWittPair W) :
    2 ≤ W.siegelGenus ∧
      W.siegelGenus < W.primaryDim ∧
      W.primaryDim ≤ 2 * W.siegelGenus ∧
      W.compDim < W.siegelGenus ∧
      W.anisoDim ≤ W.compDim := by
  rcases hW with ⟨hr, hlt⟩
  dsimp [WittTowerPair.siegelGenus, WittTowerPair.primaryDim, WittTowerPair.compDim] at hr ⊢
  exact ⟨hr, by omega, by omega, by omega, by omega⟩

/-- Witt anisotropic-kernel agreement $m - 2k = m_0 = m' - 2k'$. -/
theorem witt_aniso_kernel_agreement (W : WittTowerPair) :
    2 * W.primaryWitt ≤ W.primaryDim ∧
      2 * W.compWitt ≤ W.compDim ∧
      W.primaryDim - 2 * W.primaryWitt = W.anisoDim ∧
      W.compDim - 2 * W.compWitt = W.anisoDim := by
  dsimp [WittTowerPair.primaryDim, WittTowerPair.compDim]
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Complementary critical-point symmetry $s_0(r, m) = (r - m') / 2 > 0$ and
$s_0(r, m') = -s_0(r, m)$. -/
theorem criticalPoint_comp_symm {r m : ℕ} (hr : r < m) (hm : m ≤ 2 * r) :
    siegelCriticalPoint r m = ((r : ℝ) - ((2 * r - m : ℕ) : ℝ)) / 2 ∧
      siegelCriticalPoint r (2 * r - m) = -siegelCriticalPoint r m ∧
      0 < siegelCriticalPoint r m := by
  have hcast : ((2 * r - m : ℕ) : ℝ) = 2 * (r : ℝ) - (m : ℝ) := by
    rw [Nat.cast_sub hm, Nat.cast_mul, Nat.cast_ofNat]
  have hlt_real : (r : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hr
  dsimp [siegelCriticalPoint]
  rw [hcast]
  refine ⟨by ring, by ring, by linarith⟩

/-- Archimedean Landherr signature difference $p - q \in \mathbb{Z}$. -/
def signatureIndex (p q : ℕ) : ℤ := (p : ℤ) - (q : ℤ)
/-- Unitary diagonal Gram determinant sign $(-1)^q$. -/
def unitaryGramSign (q : ℕ) : ℤ := (-1 : ℤ) ^ q
/-- Even-index unitary diagonal Gram determinant sign equals $+1$. -/
@[scoped simp] theorem unitaryGramSign_two_mul (k : ℕ) : unitaryGramSign (2 * k) = 1 := by
  dsimp [unitaryGramSign]
  rw [pow_mul]
  norm_num
/-- Witt-normalized archimedean Hermitian discriminant sign $(-1)^k (-1)^q$. -/
def wittDiscSign (k q : ℕ) : ℤ := (-1 : ℤ) ^ k * unitaryGramSign q
/-- Hyperbolic-shifted Gram determinant $u^k d_0 \in F^\times$. -/
def gramDetPow {F : Type*} [Field F] (u d₀ : Fˣ) (k : ℕ) : Fˣ := u ^ k * d₀
/-- Witt-normalized Hermitian discriminant coset $[u^k d] \in F^\times / N$. -/
def hermitianDiscCoset {F : Type*} [Field F] (N : Subgroup Fˣ) (u : Fˣ) (k : ℕ) (d : Fˣ) :
    Fˣ ⧸ N :=
  QuotientGroup.mk (u ^ k * d)

/-- Landherr signature, Witt discriminant sign, and relative split-rank coherence. -/
theorem landherr_sig_disc_coherence (W : WittTowerPair) :
    signatureIndex W.primaryPos W.primaryNeg = signatureIndex W.compPos W.compNeg ∧
      wittDiscSign W.primaryWitt W.primaryNeg = wittDiscSign W.compWitt W.compNeg ∧
      W.primarySplitRank = min W.anisoPos W.anisoNeg + W.primaryWitt ∧
      W.compSplitRank = min W.anisoPos W.anisoNeg + W.compWitt ∧
      2 * W.primarySplitRank ≤ W.primaryDim := by
  have hsign : ∀ k : ℕ, (-1 : ℤ) ^ k * (-1 : ℤ) ^ (W.anisoNeg + k) = (-1 : ℤ) ^ W.anisoNeg := by
    intro k
    rw [pow_add, ← mul_assoc, mul_comm ((-1 : ℤ) ^ k) ((-1 : ℤ) ^ W.anisoNeg), mul_assoc,
      ← pow_add, ← two_mul, pow_mul]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [signatureIndex, WittTowerPair.primaryPos, WittTowerPair.primaryNeg,
      WittTowerPair.compPos, WittTowerPair.compNeg]
    ring
  · dsimp [wittDiscSign, unitaryGramSign, WittTowerPair.primaryNeg, WittTowerPair.compNeg]
    rw [hsign W.primaryWitt, hsign W.compWitt]
  · dsimp [WittTowerPair.primarySplitRank, WittTowerPair.primaryPos, WittTowerPair.primaryNeg]
    omega
  · dsimp [WittTowerPair.compSplitRank, WittTowerPair.compPos, WittTowerPair.compNeg]
    omega
  · dsimp [WittTowerPair.primarySplitRank, WittTowerPair.primaryPos,
      WittTowerPair.primaryNeg, WittTowerPair.primaryDim, WittTowerPair.anisoDim]
    omega

/-- Equality of Hermitian discriminant cosets in $F^\times / \mathrm{Nm}_{E/F}(E^\times)$ across
complementary Witt partners. -/
theorem hermitianDiscCoset_comp_eq {F : Type*} [Field F] (N : Subgroup Fˣ)
    {u : Fˣ} (hu : u ^ 2 = 1) (d₀ : Fˣ) (W : WittTowerPair) :
    hermitianDiscCoset N u W.primaryWitt (gramDetPow u d₀ W.primaryWitt) =
      QuotientGroup.mk d₀ ∧
      hermitianDiscCoset N u W.compWitt (gramDetPow u d₀ W.compWitt) =
        hermitianDiscCoset N u W.primaryWitt (gramDetPow u d₀ W.primaryWitt) := by
  have hpow : ∀ k : ℕ, u ^ k * gramDetPow u d₀ k = d₀ := by
    intro k
    dsimp [gramDetPow]
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, hu, one_pow, one_mul]
  unfold hermitianDiscCoset
  rw [hpow W.primaryWitt, hpow W.compWitt]
  exact ⟨rfl, rfl⟩

/-- Genus-2 odd-dimension Witt pair $(1, 0, 1, 0)$. -/
def genusTwoOddPair : WittTowerPair :=
  { anisoPos := 1, anisoNeg := 0, primaryWitt := 1, compWitt := 0 }
/-- Genus-2 split boundary Witt pair $(0, 0, 2, 0)$. -/
def genusTwoBoundaryPair : WittTowerPair :=
  { anisoPos := 0, anisoNeg := 0, primaryWitt := 2, compWitt := 0 }
/-- Genus-3 even-dimension Witt pair $(0, 0, 2, 1)$. -/
def genusThreeEvenPair : WittTowerPair :=
  { anisoPos := 0, anisoNeg := 0, primaryWitt := 2, compWitt := 1 }
/-- Genus-3 odd-dimension Witt pair $(0, 1, 2, 0)$. -/
def genusThreeOddPair : WittTowerPair :=
  { anisoPos := 0, anisoNeg := 1, primaryWitt := 2, compWitt := 0 }
/-- Genus-6 distinct-entry Witt pair $(2, 1, 3, 0)$. -/
def genusSixDistinctPair : WittTowerPair :=
  { anisoPos := 2, anisoNeg := 1, primaryWitt := 3, compWitt := 0 }
/-- Genus-10 positive distinct-entry Witt pair $(1, 3, 4, 2)$. -/
def genusTenDistinctPair : WittTowerPair :=
  { anisoPos := 1, anisoNeg := 3, primaryWitt := 4, compWitt := 2 }

/-- Ground verification of genus-2 boundary Witt pairs. -/
theorem isBoundary_genusTwo_pairs :
    IsBoundaryWittPair genusTwoOddPair ∧
      genusTwoOddPair.siegelGenus = 2 ∧
      genusTwoOddPair.primaryDim = 3 ∧
      IsBoundaryWittPair genusTwoBoundaryPair ∧
      genusTwoBoundaryPair.compDim = 0 := by
  dsimp [IsBoundaryWittPair, genusTwoOddPair, genusTwoBoundaryPair,
    WittTowerPair.siegelGenus, WittTowerPair.primaryDim, WittTowerPair.compDim,
    WittTowerPair.anisoDim]
  omega

/-- Ground verification of genus-3, genus-6, and genus-10 boundary Witt pairs. -/
theorem isBoundary_higher_genus_pairs :
    IsBoundaryWittPair genusThreeEvenPair ∧
      IsBoundaryWittPair genusThreeOddPair ∧
      IsBoundaryWittPair genusSixDistinctPair ∧
      genusSixDistinctPair.primaryDim = 9 ∧
      IsBoundaryWittPair genusTenDistinctPair := by
  dsimp [IsBoundaryWittPair, genusThreeEvenPair, genusThreeOddPair, genusSixDistinctPair,
    genusTenDistinctPair, WittTowerPair.siegelGenus, WittTowerPair.primaryDim,
    WittTowerPair.anisoDim]
  omega

/-- Dominant Cartan shell cone $a_2 \le a_1$ on $\mathbb{N}^2$. -/
def IsDominantShellPair (ab : ℕ × ℕ) : Prop := ab.2 ≤ ab.1

/-- Ground dominant shell pair $(5, 2)$. -/
def sampleDominantShell : ℕ × ℕ := (5, 2)

/-- Shear equivalence $\mathbb{N}^2 \simeq \{ab \in \mathbb{N}^2 \mid ab_2 \le ab_1\}$. -/
def dominantShellEquiv : ℕ × ℕ ≃ { ab : ℕ × ℕ // IsDominantShellPair ab } where
  toFun db := ⟨(db.2 + db.1, db.2), Nat.le_add_right db.2 db.1⟩
  invFun s := (s.1.1 - s.1.2, s.1.2)
  left_inv db := Prod.ext (Nat.add_sub_cancel_left db.2 db.1) rfl
  right_inv s := Subtype.ext (Prod.ext (Nat.add_sub_of_le s.2) rfl)

/-- Unit-normalized spherical Cartan-shell weight on $U(1, 1)(F_v)$ (split rank $1$). -/
noncomputable def siegelRankOneWeight (q : ℝ) (k : ℕ) : ℝ :=
  (1 - (q ^ 2)⁻¹) * ((q ^ 2)⁻¹) ^ k

/-- Unit-normalized spherical Cartan-shell weight on $U(2, 2)(F_v)$ (split rank $2$). -/
noncomputable def siegelRankTwoWeight (q : ℝ) (ab : ℕ × ℕ) : ℝ :=
  if ab.2 ≤ ab.1 then
    (1 - (q ^ 2)⁻¹) * (1 - (q ^ 4)⁻¹) * (q ^ (2 * ab.1 + 2 * ab.2))⁻¹
  else 0

private lemma inv_pow_bounds {q : ℝ} (hq : 1 < q) {n : ℕ} (hn : 1 ≤ n) :
    0 < (q ^ n)⁻¹ ∧ (q ^ n)⁻¹ < 1 := by
  have hgt : 1 < q ^ n := one_lt_pow₀ hq (by omega)
  exact ⟨inv_pos.mpr (zero_lt_one.trans hgt), inv_lt_one_of_one_lt₀ hgt⟩

private lemma hasSum_unit_geom {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1) :
    HasSum (fun k : ℕ ↦ (1 - x) * x ^ k) 1 := by
  have hg := (hasSum_geometric_of_lt_one hx₀ hx₁).mul_left (1 - x)
  rwa [mul_inv_cancel₀ (by linarith)] at hg

/-- Ground check of `sampleDominantShell` and `dominantShellEquiv`. -/
theorem isDominantShell_sample :
    IsDominantShellPair sampleDominantShell ∧
      (dominantShellEquiv (3, 2)).1 = sampleDominantShell := by
  refine ⟨?_, rfl⟩
  dsimp [IsDominantShellPair, sampleDominantShell]
  omega

/-- Strict positivity of `siegelRankOneWeight` for $q > 1$. -/
theorem siegelRankOneWeight_pos {q : ℝ} (hq : 1 < q) (k : ℕ) :
    0 < siegelRankOneWeight q k := by
  rcases inv_pow_bounds hq (by norm_num : 1 ≤ 2) with ⟨hpos, hlt⟩
  exact mul_pos (by linarith) (pow_pos hpos k)

/-- Exact unit `HasSum` for `siegelRankOneWeight`. -/
theorem hasSum_siegelRankOneWeight {q : ℝ} (hq : 1 < q) :
    HasSum (siegelRankOneWeight q) 1 := by
  rcases inv_pow_bounds hq (by norm_num : 1 ≤ 2) with ⟨hpos, hlt⟩
  exact hasSum_unit_geom hpos.le hlt

/-- Exact unit `tsum` for `siegelRankOneWeight`. -/
theorem tsum_siegelRankOneWeight {q : ℝ} (hq : 1 < q) :
    (∑' k : ℕ, siegelRankOneWeight q k) = 1 :=
  (hasSum_siegelRankOneWeight hq).tsum_eq

/-- Vanishing of `siegelRankTwoWeight` off the dominant chamber. -/
@[scoped simp] theorem siegelRankTwoWeight_eq_zero (q : ℝ) {ab : ℕ × ℕ}
    (hab : ¬ IsDominantShellPair ab) : siegelRankTwoWeight q ab = 0 := by
  dsimp [siegelRankTwoWeight, IsDominantShellPair] at hab ⊢
  simp only [hab, ↓reduceIte]

/-- Strict positivity of `siegelRankTwoWeight` on the dominant chamber. -/
theorem siegelRankTwoWeight_pos {q : ℝ} (hq : 1 < q) {ab : ℕ × ℕ}
    (hab : IsDominantShellPair ab) : 0 < siegelRankTwoWeight q ab := by
  dsimp [siegelRankTwoWeight, IsDominantShellPair] at hab ⊢
  simp only [hab, ↓reduceIte]
  rcases inv_pow_bounds hq (by norm_num : 1 ≤ 2) with ⟨_, hlt2⟩
  rcases inv_pow_bounds hq (by norm_num : 1 ≤ 4) with ⟨_, hlt4⟩
  exact mul_pos (mul_pos (by linarith) (by linarith))
    (inv_pos.mpr (pow_pos (zero_lt_one.trans hq) _))

/-- Exact unit `HasSum` for `siegelRankTwoWeight` without Macdonald inversion. -/
theorem hasSum_siegelRankTwoWeight {q : ℝ} (hq : 1 < q) :
    HasSum (siegelRankTwoWeight q) 1 := by
  rcases inv_pow_bounds hq (by norm_num : 1 ≤ 2) with ⟨hp2, hlt2⟩
  rcases inv_pow_bounds hq (by norm_num : 1 ≤ 4) with ⟨hp4, hlt4⟩
  let f2 : ℕ → ℝ := fun d ↦ (1 - (q ^ 2)⁻¹) * ((q ^ 2)⁻¹) ^ d
  let f4 : ℕ → ℝ := fun b ↦ (1 - (q ^ 4)⁻¹) * ((q ^ 4)⁻¹) ^ b
  have hf2 : HasSum f2 1 := hasSum_unit_geom hp2.le hlt2
  have hf4 : HasSum f4 1 := hasSum_unit_geom hp4.le hlt4
  have hf2_nn : ∀ d, 0 ≤ f2 d := fun d ↦ mul_nonneg (by linarith) (pow_nonneg hp2.le d)
  have hf4_nn : ∀ b, 0 ≤ f4 b := fun b ↦ mul_nonneg (by linarith) (pow_nonneg hp4.le b)
  have hprod : HasSum (fun x : ℕ × ℕ ↦ f2 x.1 * f4 x.2) 1 := by
    simpa using hf2.mul hf4 (Summable.mul_of_nonneg hf2.summable hf4.summable hf2_nn hf4_nn)
  have hcomp : (fun x : ℕ × ℕ ↦ f2 x.1 * f4 x.2) =
      (fun s : { ab : ℕ × ℕ // IsDominantShellPair ab } ↦ siegelRankTwoWeight q s.1) ∘
        dominantShellEquiv := by
    funext ⟨d, b⟩
    dsimp [f2, f4, siegelRankTwoWeight, dominantShellEquiv]
    simp only [Nat.le_add_right b d, ↓reduceIte]
    rw [inv_pow, inv_pow, ← pow_mul, ← pow_mul,
      show 2 * (b + d) + 2 * b = 2 * d + 4 * b by ring, pow_add, mul_inv]
    ring
  rw [hcomp] at hprod
  have hind : HasSum ({ab : ℕ × ℕ | IsDominantShellPair ab}.indicator
      (siegelRankTwoWeight q)) 1 :=
    hasSum_subtype_iff_indicator.mp ((dominantShellEquiv.hasSum_iff).mp hprod)
  have heq : {ab : ℕ × ℕ | IsDominantShellPair ab}.indicator (siegelRankTwoWeight q) =
      siegelRankTwoWeight q := by
    funext ab
    by_cases hab : IsDominantShellPair ab
    · exact Set.indicator_of_mem hab (siegelRankTwoWeight q)
    · rw [Set.indicator_of_notMem hab, siegelRankTwoWeight_eq_zero q hab]
  rwa [heq] at hind

/-- Exact unit `tsum` for `siegelRankTwoWeight`. -/
theorem tsum_siegelRankTwoWeight {q : ℝ} (hq : 1 < q) :
    (∑' ab : ℕ × ℕ, siegelRankTwoWeight q ab) = 1 :=
  (hasSum_siegelRankTwoWeight hq).tsum_eq

/-- Concrete local spherical unit-sum checks at $q_v = 2$ and $q_v = 3$. -/
theorem tsum_siegelWeights_two_three :
    (∑' k : ℕ, siegelRankOneWeight 2 k) = 1 ∧
      (∑' k : ℕ, siegelRankOneWeight 3 k) = 1 ∧
      (∑' ab : ℕ × ℕ, siegelRankTwoWeight 2 ab) = 1 ∧
      (∑' ab : ℕ × ℕ, siegelRankTwoWeight 3 ab) = 1 :=
  ⟨tsum_siegelRankOneWeight (by norm_num),
    tsum_siegelRankOneWeight (by norm_num),
    tsum_siegelRankTwoWeight (by norm_num),
    tsum_siegelRankTwoWeight (by norm_num)⟩

/-! ### Subsection 2: Convergent Lower-Rank Theta Integral and Maximal-Compact Averaging -/

/-- Weil convergence margin $\delta_{\mathrm{Weil}}(r, m') = (r : \mathbb{R}) - m'$. -/
noncomputable def weilDecayMargin (r m' : ℕ) : ℝ := (r : ℝ) - (m' : ℝ)

/-- Guarded discrete Siegel height-shell majorant $((n + 1)^{r + 1 - m'})^{-1}$. -/
noncomputable def weilShellMajorant (r m' : ℕ) (hm' : m' ≤ r + 1) (n : ℕ) : ℝ :=
  (((n : ℝ) + 1) ^ (nonnegSub (r + 1) m' hm').1)⁻¹

/-- Unitary Tamagawa volume $\tau(U(V')) = 1$ at $m' = 0$ and $2$ for $m' \ge 1$. -/
def unitaryTamagawaNum (m' : ℕ) : ℚ :=
  match m' with
  | 0 => 1
  | _ + 1 => 2

/-- Siegel–Weil calibration constant $\kappa(m') = \tau(U(V'))^{-1}$. -/
def siegelWeilKappa (m' : ℕ) : ℚ := (unitaryTamagawaNum m')⁻¹

/-- Convergent lower-rank adelic theta integral $I_\mu(g; \varphi')$ on $[U(V')]$. -/
noncomputable def compThetaIntegral {G Q' S' : Type*} [MeasurableSpace Q']
    (μ : Measure Q') (θ : G → Q' → S' → ℂ) (g : G) (φ' : S') : ℂ :=
  ∫ h, θ g h φ' ∂μ

/-- Complementary space $V'$ ($m' = 2r - m$) lies strictly in Weil's convergent range
$m' < r$ with positive decay margin $2 s_0 > 0$. -/
theorem weilDecayMargin_comp_pos {r m : ℕ} (hr : r < m) (hm : m ≤ 2 * r) :
    2 * r - m < r ∧
      weilDecayMargin r (2 * r - m) = 2 * siegelCriticalPoint r m ∧
      0 < weilDecayMargin r (2 * r - m) := by
  have hcast : ((2 * r - m : ℕ) : ℝ) = 2 * (r : ℝ) - (m : ℝ) := by
    rw [Nat.cast_sub hm, Nat.cast_mul, Nat.cast_ofNat]
  have hlt_real : (r : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hr
  dsimp [weilDecayMargin, siegelCriticalPoint]
  rw [hcast]
  refine ⟨by omega, by ring, by linarith⟩

/-- Unconditional summability of `weilShellMajorant` throughout Weil's convergent range $m' < r$. -/
theorem summable_weilShellMajorant {r m' : ℕ} (hm' : m' < r) :
    Summable (weilShellMajorant r m' (by omega)) := by
  have hbase : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have hp : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hp
  refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hbase
  · dsimp [weilShellMajorant]
    exact inv_nonneg.mpr (pow_nonneg (by positivity) _)
  · dsimp [weilShellMajorant, nonnegSub]
    rw [one_div]
    have hge1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpow : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ (r + 1 - m') :=
      pow_le_pow_right₀ hge1 (by omega)
    exact inv_anti₀ (by positivity) hpow

/-- Exact Tamagawa cancellation $\kappa(m')\,\tau(m') = 1$. -/
@[scoped simp] theorem kappa_mul_tamagawa_eq_one (m' : ℕ) :
    siegelWeilKappa m' * unitaryTamagawaNum m' = 1 := by
  cases m' with
  | zero => norm_num [siegelWeilKappa, unitaryTamagawaNum]
  | succ n => norm_num [siegelWeilKappa, unitaryTamagawaNum]

/-- Majorant integrability and Bochner norm bound for `compThetaIntegral`. -/
theorem compThetaIntegral_norm_le {G Q' S' : Type*} [MeasurableSpace Q']
    (μ : Measure Q') (θ : G → Q' → S' → ℂ) (g : G) (φ' : S') {M : Q' → ℝ}
    (hmeas : AEStronglyMeasurable (fun h ↦ θ g h φ') μ) (hintM : Integrable M μ)
    (hdom : ∀ h : Q', ‖θ g h φ'‖ ≤ M h) :
    Integrable (fun h ↦ θ g h φ') μ ∧
      ‖compThetaIntegral μ θ g φ'‖ ≤ ∫ h, M h ∂μ := by
  have hint : Integrable (fun h ↦ θ g h φ') μ :=
    hintM.mono' hmeas (Filter.Eventually.of_forall hdom)
  refine ⟨hint, ?_⟩
  calc ‖compThetaIntegral μ θ g φ'‖
    _ ≤ ∫ h, ‖θ g h φ'‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ h, M h ∂μ := integral_mono hint.norm hintM hdom

/-- Uniform Tamagawa-quotient norm bound on finite-measure $[U(V')]$. -/
theorem compThetaIntegral_finite_le {G Q' S' : Type*} [MeasurableSpace Q']
    (μ : Measure Q') [IsFiniteMeasure μ] (θ : G → Q' → S' → ℂ) (g : G) (φ' : S') {C : ℝ}
    (hmeas : AEStronglyMeasurable (fun h ↦ θ g h φ') μ)
    (hC : ∀ h : Q', ‖θ g h φ'‖ ≤ C) :
    ‖compThetaIntegral μ θ g φ'‖ ≤ C * μ.real Set.univ := by
  have hintM : Integrable (fun _ : Q' ↦ C) μ := integrable_const C
  obtain ⟨_, hle⟩ := compThetaIntegral_norm_le μ θ g φ' hmeas hintM hC
  rw [integral_const, smul_eq_mul, mul_comm] at hle
  exact hle

/-- $U(V')$-invariance of `compThetaIntegral` under right-invariant Haar measure. -/
theorem compThetaIntegral_unitary_inv {G Q' S' : Type*} [Group Q'] [MeasurableSpace Q']
    [MeasurableMul Q'] (μ : Measure Q') [μ.IsMulRightInvariant]
    (θ : G → Q' → S' → ℂ) (ω' : Q' → S' → S') (g : G) (h₀ : Q') (φ' : S')
    (hequiv : ∀ h : Q', θ g (h * h₀) (ω' h₀ φ') = θ g h φ') :
    compThetaIntegral μ θ g (ω' h₀ φ') = compThetaIntegral μ θ g φ' := by
  dsimp [compThetaIntegral]
  rw [← integral_mul_right_eq_self (fun h ↦ θ g h (ω' h₀ φ')) h₀]
  simp_rw [hequiv]

/-- $\mathbb{C}$-linearity of `compThetaIntegral` in the Schwartz section $\varphi'$. -/
theorem compThetaIntegral_linear {G Q' S' : Type*} [MeasurableSpace Q']
    [AddCommGroup S'] [Module ℂ S'] (μ : Measure Q') (θ : G → Q' → (S' →ₗ[ℂ] ℂ))
    (g : G) (c₁ c₂ : ℂ) {φ₁' φ₂' : S'}
    (h₁ : Integrable (fun h ↦ θ g h φ₁') μ) (h₂ : Integrable (fun h ↦ θ g h φ₂') μ) :
    compThetaIntegral μ (fun x h φ ↦ θ x h φ) g (c₁ • φ₁' + c₂ • φ₂') =
      c₁ * compThetaIntegral μ (fun x h φ ↦ θ x h φ) g φ₁' +
        c₂ * compThetaIntegral μ (fun x h φ ↦ θ x h φ) g φ₂' := by
  dsimp [compThetaIntegral]
  have hlin : (fun h ↦ θ g h (c₁ • φ₁' + c₂ • φ₂')) =
      fun h ↦ c₁ * θ g h φ₁' + c₂ * θ g h φ₂' := by
    funext h
    simp [map_add, map_smul]
  rw [hlin, integral_add (h₁.const_mul c₁) (h₂.const_mul c₂), integral_const_mul,
    integral_const_mul]

/-- Maximal-compact averaging operator $\pi_K$. -/
noncomputable def compactAverage {K X : Type*} [MeasurableSpace K]
    (μK : Measure K) (α : K → X → ℂ) (x : X) : ℂ :=
  ∫ k, α k x ∂μK

/-- Siegel Levi section scaling exponent $\nu_r(s) = s + r / 2$. -/
noncomputable def siegelSectionExp (r : ℕ) (s : ℝ) : ℝ := s + (r : ℝ) / 2

/-- $U(r, r)$-equivariant Rallis–Weil section embedding $\iota : \mathcal{S}' \to_{\mathbb{C}}
\mathcal{S}$. -/
def IsEquivariantSectionMap {G S S' : Type*} [AddCommGroup S] [Module ℂ S]
    [AddCommGroup S'] [Module ℂ S'] (τPrim : G → (S →ₗ[ℂ] S)) (τComp : G → (S' →ₗ[ℂ] S'))
    (ι : S' →ₗ[ℂ] S) : Prop :=
  Function.Injective ι ∧ ∀ g : G, ∀ φ' : S', ι (τComp g φ') = τPrim g (ι φ')

/-- Coordinate-wise diagonal Levi multiplier action $(v_i)_{i < n} \mapsto (\omega(g)_i v_i)$ on
$\mathbb{C}^n$. -/
def diagLeviSectionAct {G : Type*} {n : ℕ} (ω : G → Fin n → ℂ) (g : G) :
    (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun v i := ω g i * v i
  map_add' v w := by
    ext i
    exact mul_add (ω g i) (v i) (w i)
  map_smul' c v := by
    ext i
    dsimp
    exact mul_left_comm (ω g i) c (v i)

/-- Guarded coordinate inclusion $\mathbb{C}^{m'} \to_{\mathbb{C}} \mathbb{C}^m$ for $m' \le m$. -/
def compCoordEmbed (m' m : ℕ) (hm : m' ≤ m) : (Fin m' → ℂ) →ₗ[ℂ] (Fin m → ℂ) where
  toFun v i := if hi : i.1 < (nonnegSub m m' hm).1 + m' ∧ i.1 < m' then v ⟨i.1, hi.2⟩ else 0
  map_add' v w := by
    ext i
    dsimp
    split_ifs
    · rfl
    · simp
  map_smul' c v := by
    ext i
    dsimp
    split_ifs
    · rfl
    · simp

/-- Maximal-compact averaging fixes $K$-constant sections on a probability measure. -/
@[scoped simp] theorem compactAverage_const {K X : Type*} [MeasurableSpace K]
    (μK : Measure K) [IsProbabilityMeasure μK] (f : X → ℂ) (x : X) :
    compactAverage μK (fun _ y ↦ f y) x = f x := by
  dsimp [compactAverage]
  simp

/-- Right $K$-invariance of `compactAverage`. -/
theorem compactAverage_right_inv {K X : Type*} [Group K] [MeasurableSpace K] [MeasurableMul K]
    (μK : Measure K) [μK.IsMulRightInvariant] (α : K → X → ℂ) (k₀ : K) (x : X) :
    compactAverage μK (fun k y ↦ α (k * k₀) y) x = compactAverage μK α x := by
  dsimp [compactAverage]
  exact integral_mul_right_eq_self (fun k ↦ α k x) k₀

/-- Idempotence of `compactAverage`. -/
theorem compactAverage_idempotent {K X : Type*} [MeasurableSpace K]
    (μK : Measure K) [IsProbabilityMeasure μK] (α : K → X → ℂ) (x : X) :
    compactAverage μK (fun _ y ↦ compactAverage μK α y) x = compactAverage μK α x :=
  compactAverage_const μK (compactAverage μK α) x

/-- Siegel Levi scaling duality $\nu_r(s_0) = m / 2$, $\nu_r(-s_0) = (2r - m) / 2$, and
$\nu_r(s_0) + \nu_r(-s_0) = r$. -/
theorem siegelSectionExp_comp_duality {r m : ℕ} (hm : m ≤ 2 * r) :
    siegelSectionExp r (siegelCriticalPoint r m) = (m : ℝ) / 2 ∧
      siegelSectionExp r (-siegelCriticalPoint r m) = ((2 * r - m : ℕ) : ℝ) / 2 ∧
      siegelSectionExp r (siegelCriticalPoint r m) +
        siegelSectionExp r (-siegelCriticalPoint r m) = (r : ℝ) := by
  have hcast : ((2 * r - m : ℕ) : ℝ) = 2 * (r : ℝ) - (m : ℝ) := by
    rw [Nat.cast_sub hm, Nat.cast_mul, Nat.cast_ofNat]
  dsimp [siegelSectionExp, siegelCriticalPoint]
  rw [hcast]
  refine ⟨by ring, by ring, by ring⟩

/-- Injectivity of `compCoordEmbed`. -/
theorem compCoordEmbed_injective {m' m : ℕ} (hm : m' ≤ m) :
    Function.Injective (compCoordEmbed m' m hm) := by
  intro v w hvw
  ext ⟨j, hj⟩
  have happ := congrFun hvw ⟨j, lt_of_lt_of_le hj hm⟩
  have hcond : j < (nonnegSub m m' hm).1 + m' ∧ j < m' := by
    dsimp [nonnegSub]
    exact ⟨by omega, hj⟩
  dsimp [compCoordEmbed] at happ
  simpa [hcond] using happ

/-- Equivariance of `compCoordEmbed` under coordinate-wise diagonal Levi multiplier actions. -/
theorem isEquivariantSection_coordEmbed {G : Type*} {m' m : ℕ} (ω : G → Fin m → ℂ)
    (hm : m' ≤ m) :
    IsEquivariantSectionMap (diagLeviSectionAct ω)
      (diagLeviSectionAct fun g (j : Fin m') ↦ ω g ⟨j.1, lt_of_lt_of_le j.2 hm⟩)
      (compCoordEmbed m' m hm) := by
  refine ⟨compCoordEmbed_injective hm, fun g φ' ↦ ?_⟩
  ext i
  dsimp [compCoordEmbed, diagLeviSectionAct]
  split_ifs with hi
  · rfl
  · rw [mul_zero]

/-- Ground realization of `IsEquivariantSectionMap` on $\mathbb{C}^2 \hookrightarrow \mathbb{C}^4$
with distinct coordinate weights. -/
theorem isEquivariantSection_ground :
    IsEquivariantSectionMap
      (diagLeviSectionAct fun (g : ℤ) (i : Fin 4) ↦ ((g : ℂ) + (i.1 : ℂ) + 1))
      (diagLeviSectionAct fun (g : ℤ) (j : Fin 2) ↦ ((g : ℂ) + (j.1 : ℂ) + 1))
      (compCoordEmbed 2 4 (by omega)) :=
  isEquivariantSection_coordEmbed (m' := 2)
    (fun (g : ℤ) (i : Fin 4) ↦ ((g : ℂ) + (i.1 : ℂ) + 1)) (by omega)

/-! ### Subsection 3: Unitary Capelli Polynomial, Rational Constant, and Residue Identity -/

/-- Linear half-Capelli factor $s + (r - j) / 2 \in \mathbb{Q}$. -/
def capelliHalfFactorRat (r j : ℕ) (s : ℚ) : ℚ := s + ((r : ℚ) - (j : ℚ)) / 2

/-- Half-Capelli polynomial $b_r(s) = \prod_{j=0}^{r-1} (s + (r - j) / 2) \in \mathbb{Q}$. -/
def capelliHalfPolyRat (r : ℕ) (s : ℚ) : ℚ :=
  ∏ j ∈ Finset.range r, capelliHalfFactorRat r j s

/-- Weyl-symmetric rational Capelli polynomial $P_r(s) = b_r(s)\,b_r(-s) \in \mathbb{Q}$. -/
def capelliPolyRat (r : ℕ) (s : ℚ) : ℚ :=
  capelliHalfPolyRat r s * capelliHalfPolyRat r (-s)

/-- Weyl-symmetric complex Capelli polynomial $P_r(s)$ on $I_r(s, \chi)$. -/
noncomputable def capelliPolyComplex (r : ℕ) (s : ℂ) : ℂ :=
  ∏ j ∈ Finset.range r, (s + ((r : ℂ) - (j : ℂ)) / 2) * (-s + ((r : ℂ) - (j : ℂ)) / 2)

/-- Exact rational Capelli derivative $P'_{r, m} = P_r'(s_0)$ at $s_0 = (m - r) / 2$. -/
def capelliDerivRat (r m : ℕ) (hr : r < m) (hm : m ≤ 2 * r) : ℚ :=
  (-1 : ℚ) ^ (posSub m r hr).1 *
    ((Nat.factorial m : ℚ) * (Nat.factorial (nonnegSub (2 * r) m hm).1 : ℚ)) /
    (((2 : ℚ) ^ (r + r) / 2) * ((posSub m r hr).1 : ℚ))

/-- Explicit rational Ichino–Yamana residue constant $c_{m, r} \in \mathbb{Q}$. -/
def ichinoYamanaConst (r m : ℕ) (hr : r < m) (hm : m ≤ 2 * r) : ℚ :=
  (-1 : ℚ) ^ (posSub m r hr).1 * ((2 : ℚ) ^ (r + r) / 2) * ((posSub m r hr).1 : ℚ) /
    (unitaryTamagawaNum (nonnegSub (2 * r) m hm).1 * (Nat.factorial m : ℚ) *
      (Nat.factorial (nonnegSub (2 * r) m hm).1 : ℚ))

/-- Weyl symmetry $P_r(-s) = P_r(s)$ over $\mathbb{Q}$. -/
@[scoped simp] theorem capelliPolyRat_neg (r : ℕ) (s : ℚ) :
    capelliPolyRat r (-s) = capelliPolyRat r s := by
  dsimp [capelliPolyRat]
  rw [neg_neg, mul_comm]

/-- Weyl symmetry $P_r(-s) = P_r(s)$ over $\mathbb{C}$. -/
@[scoped simp] theorem capelliPolyComplex_neg (r : ℕ) (s : ℂ) :
    capelliPolyComplex r (-s) = capelliPolyComplex r s := by
  dsimp [capelliPolyComplex]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [neg_neg, mul_comm]

/-- Critical vanishing of `capelliHalfFactorRat`, `capelliHalfPolyRat`, `capelliPolyRat`, and
`capelliPolyComplex` at $\pm s_0$ across $r < m \le 2r$. -/
theorem capelliPoly_zero_at_crit {r m : ℕ} (hr : r < m) (hm : m ≤ 2 * r) :
    capelliHalfFactorRat r (2 * r - m) (-(((m : ℚ) - (r : ℚ)) / 2)) = 0 ∧
      capelliHalfPolyRat r (-(((m : ℚ) - (r : ℚ)) / 2)) = 0 ∧
      capelliPolyRat r (((m : ℚ) - (r : ℚ)) / 2) = 0 ∧
      capelliPolyComplex r ((siegelCriticalPoint r m : ℝ) : ℂ) = 0 ∧
      capelliPolyComplex r (-((siegelCriticalPoint r m : ℝ) : ℂ)) = 0 := by
  let j₀ : ℕ := 2 * r - m
  have hj₀_mem : j₀ ∈ Finset.range r := Finset.mem_range.mpr (by omega)
  have hcast_q : (j₀ : ℚ) = 2 * (r : ℚ) - (m : ℚ) := by
    rw [Nat.cast_sub hm, Nat.cast_mul, Nat.cast_ofNat]
  have hcast_c : (j₀ : ℂ) = 2 * (r : ℂ) - (m : ℂ) := by
    rw [Nat.cast_sub hm, Nat.cast_mul, Nat.cast_ofNat]
  have hfac0 : capelliHalfFactorRat r j₀ (-(((m : ℚ) - (r : ℚ)) / 2)) = 0 := by
    dsimp [capelliHalfFactorRat]
    rw [hcast_q]
    ring
  have hrat0 : capelliHalfPolyRat r (-(((m : ℚ) - (r : ℚ)) / 2)) = 0 :=
    Finset.prod_eq_zero hj₀_mem hfac0
  have hcplx0 : capelliPolyComplex r ((siegelCriticalPoint r m : ℝ) : ℂ) = 0 := by
    dsimp [capelliPolyComplex, siegelCriticalPoint]
    refine Finset.prod_eq_zero hj₀_mem ?_
    push_cast
    rw [hcast_c]
    ring
  refine ⟨hfac0, hrat0, ?_, hcplx0, ?_⟩
  · dsimp [capelliPolyRat]
    rw [hrat0, mul_zero]
  · rw [capelliPolyComplex_neg, hcplx0]

private lemma exists_hasDerivAt_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (z : ℂ)
    (hf : ∀ i ∈ s, ∃ d : ℂ, HasDerivAt (f i) d z) :
    ∃ D : ℂ, HasDerivAt (fun w ↦ ∏ i ∈ s, f i w) D z := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨0, ?_⟩
    simpa using hasDerivAt_const z (1 : ℂ)
  | insert a s ha ih =>
    obtain ⟨da, hda⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨ds, hds⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    refine ⟨da * (∏ i ∈ s, f i z) + f a z * ds, ?_⟩
    have hmul := hda.mul hds
    convert hmul using 1
    ext w
    exact Finset.prod_insert ha

private lemma prod_falling_mul_fact : ∀ (r m : ℕ), r ≤ m →
    (∏ j ∈ Finset.range r, ((m : ℂ) - (j : ℂ))) * (Nat.factorial (m - r) : ℂ) =
      (Nat.factorial m : ℂ)
  | 0, m, _ => by simp
  | r + 1, m, hrm => by
    have hr_le : r ≤ m := Nat.le_of_succ_le hrm
    have hstep : m - r = (m - (r + 1)) + 1 := by omega
    have hfact : (Nat.factorial (m - r) : ℂ) =
        ((m : ℂ) - (r : ℂ)) * (Nat.factorial (m - (r + 1)) : ℂ) := by
      rw [hstep, Nat.factorial_succ]
      push_cast
      have hcast_sub : ((m - (r + 1) : ℕ) : ℂ) + 1 = (m : ℂ) - (r : ℂ) := by
        have h1 : r + 1 ≤ m := hrm
        rw [Nat.cast_sub h1]
        push_cast
        ring
      rw [hcast_sub]
    rw [Finset.prod_range_succ, mul_assoc, ← hfact]
    exact prod_falling_mul_fact r m hr_le

private lemma prod_erase_shifted (j₀ : ℕ) : ∀ k : ℕ,
    (∏ j ∈ (Finset.range (j₀ + 1 + k)).erase j₀, (((j₀ : ℂ) - (j : ℂ)) / 2)) =
      (-1 : ℂ) ^ k * ((2 : ℂ) ^ (j₀ + k))⁻¹ * (Nat.factorial j₀ : ℂ) *
        (Nat.factorial k : ℂ)
  | 0 => by
    have herase : (Finset.range (j₀ + 1)).erase j₀ = Finset.range j₀ := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_range]
      omega
    rw [Nat.add_zero, herase]
    have hdiv : (∏ j ∈ Finset.range j₀, (((j₀ : ℂ) - (j : ℂ)) / 2)) =
        (∏ j ∈ Finset.range j₀, ((j₀ : ℂ) - (j : ℂ))) * ((2 : ℂ) ^ j₀)⁻¹ := by
      simp_rw [div_eq_mul_inv]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, inv_pow]
    have hfall := prod_falling_mul_fact j₀ j₀ le_rfl
    rw [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one] at hfall
    rw [hdiv, hfall]
    simp [mul_comm]
  | k + 1 => by
    let n : ℕ := j₀ + 1 + k
    have hn_ne : n ≠ j₀ := by omega
    have hn_not : n ∉ (Finset.range n).erase j₀ := by
      simp [Finset.mem_erase, Finset.mem_range]
    have herase : (Finset.range (n + 1)).erase j₀ =
        insert n ((Finset.range n).erase j₀) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_insert]
      omega
    change (∏ j ∈ (Finset.range (n + 1)).erase j₀, (((j₀ : ℂ) - (j : ℂ)) / 2)) = _
    rw [herase, Finset.prod_insert hn_not]
    change (((j₀ : ℂ) - (n : ℂ)) / 2) *
      (∏ j ∈ (Finset.range (j₀ + 1 + k)).erase j₀, (((j₀ : ℂ) - (j : ℂ)) / 2)) = _
    rw [prod_erase_shifted j₀ k]
    have hterm : ((j₀ : ℂ) - (n : ℂ)) / 2 = -((k : ℂ) + 1) / 2 := by
      dsimp [n]
      push_cast
      ring
    rw [hterm, div_eq_mul_inv, Nat.factorial_succ]
    push_cast
    rw [pow_succ (-1 : ℂ) k, show j₀ + (k + 1) = (j₀ + k) + 1 by omega,
      pow_succ (2 : ℂ) (j₀ + k), mul_inv]
    ring

/-- Exact complex derivative $P_r'(s_0) = (-1)^{m-r} 2^{1-2r} m!\,(2r-m)! / (m - r)$. -/
theorem hasDerivAt_capelliPoly_crit {r m : ℕ} (hr : r < m) (hm : m ≤ 2 * r) :
    HasDerivAt (capelliPolyComplex r)
      ((capelliDerivRat r m hr hm : ℚ) : ℂ)
      ((siegelCriticalPoint r m : ℝ) : ℂ) := by
  let z₀ : ℂ := ((siegelCriticalPoint r m : ℝ) : ℂ)
  let j₀ : ℕ := 2 * r - m
  let g : ℕ → ℂ → ℂ := fun j w ↦
    (w + ((r : ℂ) - (j : ℂ)) / 2) * (-w + ((r : ℂ) - (j : ℂ)) / 2)
  have hj₀_mem : j₀ ∈ Finset.range r := Finset.mem_range.mpr (by omega)
  have hcast_j₀ : (j₀ : ℂ) = 2 * (r : ℂ) - (m : ℂ) := by
    rw [Nat.cast_sub hm, Nat.cast_mul, Nat.cast_ofNat]
  have hz₀_eq : z₀ = ((m : ℂ) - (r : ℂ)) / 2 := by
    dsimp [z₀, siegelCriticalPoint]
    push_cast
    rfl
  have hgj₀_zero : g j₀ z₀ = 0 := by
    dsimp [g]
    rw [hz₀_eq, hcast_j₀]
    ring
  have hgj₀_deriv : HasDerivAt (g j₀) (-((m : ℂ) - (r : ℂ))) z₀ := by
    have h1 : HasDerivAt (fun w : ℂ ↦ w + ((r : ℂ) - (j₀ : ℂ)) / 2) 1 z₀ :=
      (hasDerivAt_id z₀).add_const _
    have h2 : HasDerivAt (fun w : ℂ ↦ -w + ((r : ℂ) - (j₀ : ℂ)) / 2) (-1) z₀ :=
      (hasDerivAt_id z₀).neg.add_const _
    have hm12 := h1.mul h2
    convert hm12 using 1
    rw [hz₀_eq, hcast_j₀]
    ring
  obtain ⟨D_rem, hrem⟩ := exists_hasDerivAt_finset_prod ((Finset.range r).erase j₀) g z₀
    (fun j _ ↦ ⟨_, ((hasDerivAt_id z₀).add_const _).mul ((hasDerivAt_id z₀).neg.add_const _)⟩)
  have hprod_fn : capelliPolyComplex r =
      fun w ↦ g j₀ w * ∏ j ∈ (Finset.range r).erase j₀, g j w := by
    funext w
    dsimp [capelliPolyComplex, g]
    exact (Finset.mul_prod_erase (Finset.range r) (fun j ↦ g j w) hj₀_mem).symm
  rw [hprod_fn]
  have hcomb := hgj₀_deriv.mul hrem
  rw [hgj₀_zero, zero_mul, add_zero] at hcomb
  convert hcomb using 1
  have hfac_eval : ∀ j : ℕ, g j z₀ =
      (((m : ℂ) - (j : ℂ)) / 2) * (((j₀ : ℂ) - (j : ℂ)) / 2) := by
    intro j
    dsimp [g]
    rw [hz₀_eq, hcast_j₀]
    ring
  simp_rw [hfac_eval]
  rw [Finset.prod_mul_distrib, ← mul_assoc]
  have hfirst_j₀ : (((m : ℂ) - (j₀ : ℂ)) / 2) = (m : ℂ) - (r : ℂ) := by
    rw [hcast_j₀]
    ring
  have hP1 : -((m : ℂ) - (r : ℂ)) *
      (∏ j ∈ (Finset.range r).erase j₀, (((m : ℂ) - (j : ℂ)) / 2)) =
      -(∏ j ∈ Finset.range r, (((m : ℂ) - (j : ℂ)) / 2)) := by
    rw [neg_mul, neg_inj, ← hfirst_j₀]
    exact Finset.mul_prod_erase (Finset.range r) (fun j ↦ ((m : ℂ) - (j : ℂ)) / 2) hj₀_mem
  have hP1_val : (∏ j ∈ Finset.range r, (((m : ℂ) - (j : ℂ)) / 2)) =
      ((2 : ℂ) ^ r)⁻¹ * ((Nat.factorial m : ℂ) / (Nat.factorial (m - r) : ℂ)) := by
    simp_rw [div_eq_mul_inv]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, inv_pow, mul_comm]
    congr 1
    have hne : (Nat.factorial (m - r) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [← prod_falling_mul_fact r m hr.le, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  let k : ℕ := m - (r + 1)
  have hr_eq : r = j₀ + 1 + k := by omega
  have hP2_val : (∏ j ∈ (Finset.range r).erase j₀, (((j₀ : ℂ) - (j : ℂ)) / 2)) =
      (-1 : ℂ) ^ k * ((2 : ℂ) ^ (j₀ + k))⁻¹ * (Nat.factorial j₀ : ℂ) *
        (Nat.factorial k : ℂ) := by
    rw [hr_eq]
    exact prod_erase_shifted j₀ k
  rw [hP1, hP1_val, hP2_val]
  have hd_eq : m - r = k + 1 := by omega
  have hpow2 : ((2 : ℂ) ^ r)⁻¹ * ((2 : ℂ) ^ (j₀ + k))⁻¹ = ((2 : ℂ) ^ (r + r) / 2)⁻¹ := by
    have hrr : r + (j₀ + k) + 1 = r + r := by omega
    rw [← mul_inv, ← pow_add, ← hrr, pow_succ, mul_div_cancel_right₀ _ two_ne_zero]
  have hfact_d : (Nat.factorial (m - r) : ℂ) = ((m - r : ℕ) : ℂ) * (Nat.factorial k : ℂ) := by
    rw [hd_eq, Nat.factorial_succ]
    push_cast
    rfl
  have hfk_ne : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hrhs : -(((2 : ℂ) ^ r)⁻¹ * ((Nat.factorial m : ℂ) / (Nat.factorial (m - r) : ℂ))) *
      ((-1 : ℂ) ^ k * ((2 : ℂ) ^ (j₀ + k))⁻¹ * (Nat.factorial j₀ : ℂ) *
        (Nat.factorial k : ℂ)) =
      (-1 : ℂ) ^ (m - r) * ((Nat.factorial m : ℂ) * (Nat.factorial j₀ : ℂ)) *
        ((2 : ℂ) ^ (r + r) / 2)⁻¹ * (((m - r : ℕ) : ℂ))⁻¹ := by
    have hsign_d : -((-1 : ℂ) ^ k) = (-1 : ℂ) ^ (m - r) := by
      rw [hd_eq, pow_succ]
      ring
    rw [hfact_d, div_eq_mul_inv (Nat.factorial m : ℂ), mul_inv]
    calc -(((2 : ℂ) ^ r)⁻¹ * ((Nat.factorial m : ℂ) *
          ((((m - r : ℕ) : ℂ))⁻¹ * ((Nat.factorial k : ℂ))⁻¹))) *
          ((-1 : ℂ) ^ k * ((2 : ℂ) ^ (j₀ + k))⁻¹ * (Nat.factorial j₀ : ℂ) *
            (Nat.factorial k : ℂ))
      _ = (-((-1 : ℂ) ^ k)) * ((Nat.factorial m : ℂ) * (Nat.factorial j₀ : ℂ)) *
            (((2 : ℂ) ^ r)⁻¹ * ((2 : ℂ) ^ (j₀ + k))⁻¹) * (((m - r : ℕ) : ℂ))⁻¹ *
            (((Nat.factorial k : ℂ))⁻¹ * (Nat.factorial k : ℂ)) := by ring
      _ = (-1 : ℂ) ^ (m - r) * ((Nat.factorial m : ℂ) * (Nat.factorial j₀ : ℂ)) *
            ((2 : ℂ) ^ (r + r) / 2)⁻¹ * (((m - r : ℕ) : ℂ))⁻¹ := by
          rw [hsign_d, hpow2, inv_mul_cancel₀ hfk_ne, mul_one]
  rw [hrhs]
  dsimp [capelliDerivRat, posSub, nonnegSub, j₀]
  push_cast
  rw [div_eq_mul_inv, mul_inv]
  ring

/-- Nonvanishing of `capelliDerivRat` across $r < m \le 2r$. -/
theorem capelliDerivRat_ne_zero {r m : ℕ} (hr : r < m) (hm : m ≤ 2 * r) :
    capelliDerivRat r m hr hm ≠ 0 := by
  dsimp [capelliDerivRat, posSub, nonnegSub]
  have hsign : (-1 : ℚ) ^ (m - r) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfm : (Nat.factorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfm' : (Nat.factorial (2 * r - m) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp2 : (2 : ℚ) ^ (r + r) / 2 ≠ 0 := by positivity
  have hd : ((m - r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact div_ne_zero (mul_ne_zero hsign (mul_ne_zero hfm hfm')) (mul_ne_zero hp2 hd)

/-- Exact product identity $P'_{r, m} \cdot c_{m, r} = \kappa(2r - m)$. -/
theorem capelliDeriv_mul_ichinoConst {r m : ℕ} (hr : r < m) (hm : m ≤ 2 * r) :
    capelliDerivRat r m hr hm * ichinoYamanaConst r m hr hm =
      siegelWeilKappa (2 * r - m) := by
  dsimp [capelliDerivRat, ichinoYamanaConst, siegelWeilKappa, posSub, nonnegSub]
  have hfm : (Nat.factorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfm' : (Nat.factorial (2 * r - m) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp2 : (2 : ℚ) ^ (r + r) / 2 ≠ 0 := by positivity
  have hd : ((m - r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcommon : (Nat.factorial m : ℚ) * (Nat.factorial (2 * r - m) : ℚ) *
      ((2 : ℚ) ^ (r + r) / 2) * ((m - r : ℕ) : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hfm hfm') hp2) hd
  have hsq : (-1 : ℚ) ^ (m - r) * (-1 : ℚ) ^ (m - r) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [div_mul_div_comm]
  have hnum : (-1 : ℚ) ^ (m - r) * ((Nat.factorial m : ℚ) * (Nat.factorial (2 * r - m) : ℚ)) *
      ((-1 : ℚ) ^ (m - r) * ((2 : ℚ) ^ (r + r) / 2) * ((m - r : ℕ) : ℚ)) =
      ((-1 : ℚ) ^ (m - r) * (-1 : ℚ) ^ (m - r)) *
        ((Nat.factorial m : ℚ) * (Nat.factorial (2 * r - m) : ℚ) *
          ((2 : ℚ) ^ (r + r) / 2) * ((m - r : ℕ) : ℚ)) := by ring
  have hden : ((2 : ℚ) ^ (r + r) / 2 * ((m - r : ℕ) : ℚ)) *
      (unitaryTamagawaNum (2 * r - m) * (Nat.factorial m : ℚ) *
        (Nat.factorial (2 * r - m) : ℚ)) =
      unitaryTamagawaNum (2 * r - m) *
        ((Nat.factorial m : ℚ) * (Nat.factorial (2 * r - m) : ℚ) *
          ((2 : ℚ) ^ (r + r) / 2) * ((m - r : ℕ) : ℚ)) := by ring
  rw [hnum, hsq, hden, mul_div_mul_right 1 _ hcommon, one_div]

/-- Nonvanishing $c_{m, r} \ne 0$ across $r < m \le 2r$. -/
theorem ichinoYamanaConst_ne_zero {r m : ℕ} (hr : r < m) (hm : m ≤ 2 * r) :
    ichinoYamanaConst r m hr hm ≠ 0 := by
  intro hzero
  have hprod := capelliDeriv_mul_ichinoConst hr hm
  rw [hzero, mul_zero] at hprod
  have hkappa : siegelWeilKappa (2 * r - m) ≠ 0 := by
    cases 2 * r - m with
    | zero => norm_num [siegelWeilKappa, unitaryTamagawaNum]
    | succ n => norm_num [siegelWeilKappa, unitaryTamagawaNum]
  exact hkappa hprod.symm

/-- Strict positivity of $|c_{m, r}|$ in $\mathbb{R}$ and $\|c_{m, r}\|$ in $\mathbb{C}$. -/
theorem ichinoYamanaConst_abs_pos {r m : ℕ} (hr : r < m) (hm : m ≤ 2 * r) :
    0 < |((ichinoYamanaConst r m hr hm : ℚ) : ℝ)| ∧
      0 < ‖((ichinoYamanaConst r m hr hm : ℚ) : ℂ)‖ := by
  have hne := ichinoYamanaConst_ne_zero hr hm
  exact ⟨abs_pos.mpr (Rat.cast_ne_zero.mpr hne), norm_pos_iff.mpr (Rat.cast_ne_zero.mpr hne)⟩

/-- Benchmark evaluations $c_{3, 2} = -2/3$ and $c_{4, 2} = 2/3$ at genus $r = 2$. -/
theorem ichinoYamanaConst_eval_genus2 :
    ichinoYamanaConst 2 3 (by omega) (by omega) = -2 / 3 ∧
      ichinoYamanaConst 2 4 (by omega) (by omega) = 2 / 3 := by
  dsimp [ichinoYamanaConst, unitaryTamagawaNum, posSub, nonnegSub]
  norm_num [Nat.factorial]

/-- Benchmark evaluations $c_{4, 3} = -1/3$ and $c_{5, 3} = 4/15$ at genus $r = 3$. -/
theorem ichinoYamanaConst_eval_genus3 :
    ichinoYamanaConst 3 4 (by omega) (by omega) = -1 / 3 ∧
      ichinoYamanaConst 3 5 (by omega) (by omega) = 4 / 15 := by
  dsimp [ichinoYamanaConst, unitaryTamagawaNum, posSub, nonnegSub]
  norm_num [Nat.factorial]

/-- Punctured simple-pole residue predicate $\lim_{s \to s_0,\, s \ne s_0} (s - s_0) E(g, s) =
A_{-1}(g)$. -/
def HasSimplePoleResidue {G : Type*} (E : G → ℂ → ℂ) (s₀ : ℂ) (resE : G → ℂ) : Prop :=
  ∀ g : G, Tendsto (fun s : ℂ ↦ (s - s₀) * E g s) (𝓝[≠] s₀) (𝓝 (resE g))

/-- Model simple-pole family $A_{-1}(g) / (s - s_0)$. -/
noncomputable def canonicalSimplePole {G : Type*} (resE : G → ℂ) (s₀ : ℂ) (g : G) (s : ℂ) : ℂ :=
  resE g / (s - s₀)

/-- Ground producer verifying `HasSimplePoleResidue` on `canonicalSimplePole`. -/
theorem hasSimplePole_canonical {G : Type*} (resE : G → ℂ) (s₀ : ℂ) :
    HasSimplePoleResidue (canonicalSimplePole resE s₀) s₀ resE := by
  intro g
  have hev : (fun s : ℂ ↦ (s - s₀) * canonicalSimplePole resE s₀ g s) =ᶠ[𝓝[≠] s₀]
      fun _ : ℂ ↦ resE g := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
    dsimp [canonicalSimplePole]
    exact mul_div_cancel₀ (resE g) hne
  exact tendsto_const_nhds.congr' hev.symm

/-- Punctured Laurent decomposition $E(g, s) = A_{-1}(g)/(s - s_0) + H(g, s)$ ($s \ne s_0$) implies
`HasSimplePoleResidue`. -/
theorem hasSimplePole_of_laurent {G : Type*} {E H : G → ℂ → ℂ} {s₀ : ℂ} {resE : G → ℂ}
    (hlaurent : ∀ g : G, ∀ s : ℂ, s ≠ s₀ → E g s = resE g / (s - s₀) + H g s)
    (hcont : ∀ g : G, ContinuousAt (H g) s₀) :
    HasSimplePoleResidue E s₀ resE := by
  intro g
  have hev : (fun s : ℂ ↦ (s - s₀) * E g s) =ᶠ[𝓝[≠] s₀]
      fun s : ℂ ↦ resE g + (s - s₀) * H g s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
    rw [hlaurent g s hs, mul_add, mul_div_cancel₀ (resE g) hne]
  have hlim : Tendsto (fun s : ℂ ↦ resE g + (s - s₀) * H g s) (𝓝[≠] s₀) (𝓝 (resE g)) := by
    have hc : ContinuousAt (fun s : ℂ ↦ s - s₀) s₀ := continuousAt_id.sub continuousAt_const
    have hsub : Tendsto (fun s : ℂ ↦ s - s₀) (𝓝[≠] s₀) (𝓝 0) := by
      simpa [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hH : Tendsto (H g) (𝓝[≠] s₀) (𝓝 (H g s₀)) :=
      (hcont g).tendsto.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.add (hsub.mul hH)
  exact hlim.congr' hev.symm

/-- Capelli-regularized punctured limit $\lim_{s \to s_0,\, s \ne s_0} P_r(s) E(g, s) =
P'_{r, m} A_{-1}(g)$. -/
theorem tendsto_capelli_mul_pole {G : Type*} {r m : ℕ} (hr : r < m) (hm : m ≤ 2 * r)
    {E : G → ℂ → ℂ} {resE : G → ℂ}
    (hpole : HasSimplePoleResidue E ((siegelCriticalPoint r m : ℝ) : ℂ) resE) (g : G) :
    Tendsto (fun s : ℂ ↦ capelliPolyComplex r s * E g s)
      (𝓝[≠] ((siegelCriticalPoint r m : ℝ) : ℂ))
      (𝓝 (((capelliDerivRat r m hr hm : ℚ) : ℂ) * resE g)) := by
  let s₀ : ℂ := ((siegelCriticalPoint r m : ℝ) : ℂ)
  have hderiv := hasDerivAt_capelliPoly_crit hr hm
  have hzero := (capelliPoly_zero_at_crit hr hm).2.2.2.1
  have hslope : Tendsto (slope (capelliPolyComplex r) s₀) (𝓝[≠] s₀)
      (𝓝 ((capelliDerivRat r m hr hm : ℚ) : ℂ)) := hderiv.tendsto_slope
  have hev : (fun s : ℂ ↦ slope (capelliPolyComplex r) s₀ s * ((s - s₀) * E g s)) =ᶠ[𝓝[≠] s₀]
      fun s : ℂ ↦ capelliPolyComplex r s * E g s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hne : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
    rw [slope_def_field, hzero, sub_zero, ← mul_assoc, div_mul_cancel₀ _ hne]
  exact (hslope.mul (hpole g)).congr' hev

/-- **Ichino–Yamana Complementary Residue–Theta Identity** (Ichino 2004, Thms. 1.1 & 4.1;
Yamana 2011, Thm. 2.2): when $r \ge 2$, $r < m \le 2r$, and $m_0 \le 2r - m$, the simple residue of
$E(g, s; \Phi)$ at $s_0 = (m - r) / 2$ equals $c_{m, r} I_\mu(g; \Phi'_K)$. -/
theorem ichino_yamana_residue_eq {G Q' S' : Type*} [MeasurableSpace Q']
    {r m m₀ : ℕ} (hr : r < m) (hm : m ≤ 2 * r) (hm₀ : m₀ ≤ 2 * r - m)
    (μ : Measure Q') (θ : G → Q' → S' → ℂ) (φ'K : S')
    {E : G → ℂ → ℂ} {resE : G → ℂ}
    (hpole : HasSimplePoleResidue E ((siegelCriticalPoint r m : ℝ) : ℂ) resE)
    (hcapelli : ∀ g : G, Tendsto (fun s : ℂ ↦ capelliPolyComplex r s * E g s)
      (𝓝[≠] ((siegelCriticalPoint r m : ℝ) : ℂ))
      (𝓝 (((siegelWeilKappa (2 * r - m) : ℚ) : ℂ) * compThetaIntegral μ θ g φ'K))) (g : G) :
    m₀ ≤ (complementaryDimSub r m hm).1 ∧
      resE g = ((ichinoYamanaConst r m hr hm : ℚ) : ℂ) * compThetaIntegral μ θ g φ'K ∧
      Tendsto (fun s : ℂ ↦ (s - ((siegelCriticalPoint r m : ℝ) : ℂ)) * E g s)
        (𝓝[≠] ((siegelCriticalPoint r m : ℝ) : ℂ))
        (𝓝 (((ichinoYamanaConst r m hr hm : ℚ) : ℂ) * compThetaIntegral μ θ g φ'K)) := by
  have ht1 := tendsto_capelli_mul_pole hr hm hpole g
  have ht2 := hcapelli g
  have heq : ((capelliDerivRat r m hr hm : ℚ) : ℂ) * resE g =
      ((siegelWeilKappa (2 * r - m) : ℚ) : ℂ) * compThetaIntegral μ θ g φ'K :=
    tendsto_nhds_unique ht1 ht2
  have hmul_q : ((capelliDerivRat r m hr hm : ℚ) : ℂ) * ((ichinoYamanaConst r m hr hm : ℚ) : ℂ) =
      ((siegelWeilKappa (2 * r - m) : ℚ) : ℂ) := by
    exact_mod_cast capelliDeriv_mul_ichinoConst hr hm
  have hderiv_ne : ((capelliDerivRat r m hr hm : ℚ) : ℂ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (capelliDerivRat_ne_zero hr hm)
  have hres : resE g =
      ((ichinoYamanaConst r m hr hm : ℚ) : ℂ) * compThetaIntegral μ θ g φ'K := by
    apply mul_left_cancel₀ hderiv_ne
    rw [heq, ← mul_assoc, hmul_q]
  refine ⟨hm₀, hres, ?_⟩
  rw [← hres]
  exact hpole g

/-! ### Subsection 4: Singular Rank-$m'$ Fourier Support and Boundary $m = 2r$ Specialization -/

/-- Hermitian moment matrix $X^{\mathrm{H}} T' X \in \mathrm{Mat}_{r \times r}(K)$. -/
def hermitianMomentMatrix {K : Type*} [CommRing K] [StarRing K] {m' r : ℕ}
    (T' : Matrix (Fin m') (Fin m') K) (X : Matrix (Fin m') (Fin r) K) :
    Matrix (Fin r) (Fin r) K :=
  Xᴴ * T' * X

/-- Complementary representation fiber $\{X \mid X^{\mathrm{H}} T' X = \beta\}$. -/
def momentFiber {K : Type*} [CommRing K] [StarRing K] {m' r : ℕ}
    (T' : Matrix (Fin m') (Fin m') K) (β : Matrix (Fin r) (Fin r) K) :
    Set (Matrix (Fin m') (Fin r) K) :=
  {X | hermitianMomentMatrix T' X = β}

/-- Top-left $m' \times m'$ block embedding into $\mathrm{Mat}_{r \times r}(K)$. -/
def embedCompGram {K : Type*} [Zero K] (m' r : ℕ) (hm' : m' ≤ r)
    (T' : Matrix (Fin m') (Fin m') K) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun i j ↦
    if h : i.1 < (nonnegSub r m' hm').1 + m' ∧ i.1 < m' ∧ j.1 < m' then
      T' ⟨i.1, h.2.1⟩ ⟨j.1, h.2.2⟩
    else 0

/-- Standard frame matrix $E_{m', r} = [I_{m'} \mid 0] \in \mathrm{Mat}_{m' \times r}(K)$. -/
def stdCompFrameMatrix (K : Type*) [Zero K] [One K] (m' r : ℕ) (hm' : m' ≤ r) :
    Matrix (Fin m') (Fin r) K :=
  Matrix.of fun i j ↦
    if i.1 < (nonnegSub r m' hm').1 + m' ∧ i.1 = j.1 then 1 else 0

/-- Universal rank bound $\mathrm{rank}(X^{\mathrm{H}} T' X) \le m'$. -/
theorem rank_momentMatrix_le {K : Type*} [Field K] [StarRing K] {m' r : ℕ}
    (T' : Matrix (Fin m') (Fin m') K) (X : Matrix (Fin m') (Fin r) K) :
    (hermitianMomentMatrix T' X).rank ≤ m' := by
  dsimp [hermitianMomentMatrix]
  exact (Matrix.rank_mul_le_left (Xᴴ * T') X).trans
    ((Matrix.rank_mul_le_left Xᴴ T').trans (Matrix.rank_le_width Xᴴ))

/-- Empty representation fiber whenever $\mathrm{rank}(\beta) > 2r - m$. -/
theorem momentFiber_empty_of_rank_gt {K : Type*} [Field K] [StarRing K] {r m : ℕ}
    (hm : m ≤ 2 * r) (T' : Matrix (Fin (2 * r - m)) (Fin (2 * r - m)) K)
    {β : Matrix (Fin r) (Fin r) K} (hrank : 2 * r - m < β.rank) :
    momentFiber T' β = ∅ ∧ (nonnegSub (2 * r) m hm).1 < β.rank := by
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun X hX ↦ ?_, hrank⟩
  change hermitianMomentMatrix T' X = β at hX
  have hle := rank_momentMatrix_le T' X
  rw [hX] at hle
  exact not_lt_of_ge hle hrank

/-- Automatic emptiness of nonsingular ($\det \beta \ne 0$) complementary fibers in
$r < m \le 2r$. -/
theorem momentFiber_empty_of_det_ne {K : Type*} [Field K] [StarRing K] {r m : ℕ}
    (hr : r < m) (hm : m ≤ 2 * r) (T' : Matrix (Fin (2 * r - m)) (Fin (2 * r - m)) K)
    {β : Matrix (Fin r) (Fin r) K} (hdet : β.det ≠ 0) :
    momentFiber T' β = ∅ := by
  have hrank_eq : β.rank = r := by
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin]
  have hgt : 2 * r - m < β.rank := by omega
  exact (momentFiber_empty_of_rank_gt hm T' hgt).1

/-- Non-vacuous realization $E_{m', r}^{\mathrm{H}} T' E_{m', r} = \mathrm{emb}_{m', r}(T')$. -/
theorem stdCompFrame_mem_momentFiber {K : Type*} [CommRing K] [StarRing K] {m' r : ℕ}
    (hm' : m' ≤ r) (T' : Matrix (Fin m') (Fin m') K) :
    stdCompFrameMatrix K m' r hm' ∈ momentFiber T' (embedCompGram m' r hm' T') := by
  change hermitianMomentMatrix T' (stdCompFrameMatrix K m' r hm') = embedCompGram m' r hm' T'
  have hn : m' + (nonnegSub r m' hm').1 = r := (nonnegSub r m' hm').2
  ext i j
  simp only [hermitianMomentMatrix, stdCompFrameMatrix, embedCompGram, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs with hcond
  · rcases hcond with ⟨hi_r, hi, hj⟩
    have hj_r : j.1 < (nonnegSub r m' hm').1 + m' := by omega
    rw [Finset.sum_eq_single ⟨j.1, hj⟩]
    · rw [Finset.sum_eq_single ⟨i.1, hi⟩]
      · simp [hi_r, hj_r]
      · intro a _ ha
        have hne : a.1 ≠ i.1 := fun hval ↦ ha (Fin.ext hval)
        simp [hne]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · intro b _ hb
      have hne : b.1 ≠ j.1 := fun hval ↦ hb (Fin.ext hval)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · have hnot : ¬ (i.1 < m' ∧ j.1 < m') := fun ⟨hi, hj⟩ ↦ hcond ⟨by omega, hi, hj⟩
    by_cases hj : j.1 < m'
    · have hi : ¬ i.1 < m' := fun hi ↦ hnot ⟨hi, hj⟩
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hs0 : (∑ a : Fin m',
          star (if a.1 < (nonnegSub r m' hm').1 + m' ∧ a.1 = i.1 then (1 : K) else 0) *
            T' a b) = 0 := by
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hne : a.1 ≠ i.1 := by omega
        simp [hne]
      rw [hs0, zero_mul]
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne : b.1 ≠ j.1 := by omega
      simp [hne]

/-- Singular Fourier-coefficient matching and automatic vanishing above rank $2r - m$. -/
theorem residue_fourier_rank_vanish {G K : Type*} [Field K] [StarRing K] {r m : ℕ}
    (hr : r < m) (hm : m ≤ 2 * r)
    (T' : Matrix (Fin (2 * r - m)) (Fin (2 * r - m)) K)
    (resCoeff thetaCoeff : Matrix (Fin r) (Fin r) K → G → ℂ)
    (hmatch : ∀ β g, resCoeff β g = ((ichinoYamanaConst r m hr hm : ℚ) : ℂ) * thetaCoeff β g)
    (hsupp : ∀ β g, momentFiber T' β = ∅ → thetaCoeff β g = 0)
    (β : Matrix (Fin r) (Fin r) K) (g : G) :
    (2 * r - m < β.rank → resCoeff β g = 0) ∧
      (β.rank ≤ 2 * r - m →
        resCoeff β g = ((ichinoYamanaConst r m hr hm : ℚ) : ℂ) * thetaCoeff β g) := by
  refine ⟨fun hgt ↦ ?_, fun _ ↦ hmatch β g⟩
  have hemp := (momentFiber_empty_of_rank_gt hm T' hgt).1
  rw [hmatch β g, hsupp β g hemp, mul_zero]

/-- Explicit boundary constant $c_{2r, r} = (-1)^r (2^{2r}/2)\,r / (2r)! \ne 0$. -/
theorem ichinoConst_boundary_two_r {r : ℕ} (hr : 2 ≤ r) :
    ichinoYamanaConst r (2 * r) (by omega) le_rfl =
      (-1 : ℚ) ^ r * ((2 : ℚ) ^ (r + r) / 2) * (r : ℚ) / (Nat.factorial (2 * r) : ℚ) ∧
      ichinoYamanaConst r (2 * r) (by omega) le_rfl ≠ 0 := by
  refine ⟨?_, ichinoYamanaConst_ne_zero (by omega) le_rfl⟩
  dsimp [ichinoYamanaConst, posSub, nonnegSub, unitaryTamagawaNum]
  have hsub1 : 2 * r - r = r := by omega
  have hsub0 : 2 * r - 2 * r = 0 := Nat.sub_self (2 * r)
  rw [hsub1, hsub0]
  simp [Nat.factorial_zero]

/-- Boundary $m = 2r$ ($m' = 0$, $s_0 = r/2$) specialization: $I_\mu(g; \Phi'_K)$ and $A_{-1}(g)$
are constant scalar multiples of $\mathbf{1}_G$ with vanishing positive-rank Fourier support. -/
theorem boundary_two_r_const_residue {G Q' S' K : Type*} [MeasurableSpace Q']
    [Field K] [StarRing K] {r : ℕ} (hr : 2 ≤ r)
    (μ : Measure Q') [IsProbabilityMeasure μ] (c₀ : ℂ) (φ'K : S')
    (T' : Matrix (Fin (2 * r - 2 * r)) (Fin (2 * r - 2 * r)) K)
    {resE : G → ℂ}
    (hres : ∀ g : G, resE g =
      ((ichinoYamanaConst r (2 * r) (by omega) le_rfl : ℚ) : ℂ) *
        compThetaIntegral μ (fun _ _ _ ↦ c₀) g φ'K) :
    (∀ g : G, compThetaIntegral μ (fun _ _ _ ↦ c₀) g φ'K = c₀) ∧
      (∀ g : G, resE g = ((ichinoYamanaConst r (2 * r) (by omega) le_rfl : ℚ) : ℂ) * c₀) ∧
      (∀ β : Matrix (Fin r) (Fin r) K, 0 < β.rank → momentFiber T' β = ∅) := by
  have hconst : ∀ g : G, compThetaIntegral μ (fun _ _ _ ↦ c₀) g φ'K = c₀ := by
    intro g
    dsimp [compThetaIntegral]
    simp
  refine ⟨hconst, fun g ↦ ?_, fun β hpos ↦ ?_⟩
  · rw [hres g, hconst g]
  · have hpos' : 2 * r - 2 * r < β.rank := by simpa using hpos
    exact (momentFiber_empty_of_rank_gt (le_rfl : 2 * r ≤ 2 * r) T' hpos').1

/-! ### Subsection 5: Sharpness and Yamana's Complementary Vanishing Dichotomy ($m_0 > 2r - m$) -/

/-- Exact Witt-tower existence criterion: $m_0 + 2k' = 2r - m$ is solvable iff $m_0 \le 2r - m$. -/
theorem exists_comp_partner_iff {r m m₀ k : ℕ} (hm : m ≤ 2 * r) (hk : m = m₀ + 2 * k) :
    (∃ k' : ℕ, m₀ + 2 * k' = 2 * r - m) ↔ m₀ ≤ 2 * r - m := by
  constructor
  · rintro ⟨k', hk'⟩
    omega
  · intro hm₀
    have hle : m₀ + k ≤ r := by omega
    refine ⟨(nonnegSub r (m₀ + k) hle).1, ?_⟩
    dsimp [nonnegSub]
    omega

/-- Non-existence of a complementary Witt partner when $m_0 > 2r - m$. -/
theorem no_comp_partner_of_aniso_gt {r m m₀ : ℕ} (hm : m ≤ 2 * r) (hgt : 2 * r - m < m₀) :
    (nonnegSub (2 * r) m hm).1 < m₀ ∧
      (¬ ∃ k' : ℕ, m₀ + 2 * k' = 2 * r - m) ∧
      (¬ ∃ W : WittTowerPair, W.siegelGenus = r ∧ W.primaryDim = m ∧ W.anisoDim = m₀) := by
  refine ⟨hgt, ?_, ?_⟩
  · rintro ⟨k', hk'⟩
    omega
  · rintro ⟨W, rfl, rfl, rfl⟩
    have hcomp := compDim_eq_two_genus_sub W
    dsimp [WittTowerPair.compDim] at hcomp
    omega

/-- Anisotropic sharpness: every anisotropic Hermitian module ($m_0 = m$) in $r < m \le 2r$ fails to
admit a complementary Witt partner. -/
theorem anisotropic_no_comp_partner {r m : ℕ} (hr : r < m) (hm : m ≤ 2 * r) :
    2 * r - m < m ∧
      (¬ ∃ k' : ℕ, m + 2 * k' = 2 * r - m) ∧
      (¬ ∃ W : WittTowerPair, W.siegelGenus = r ∧ W.primaryDim = m ∧ W.anisoDim = m) := by
  have hgt : 2 * r - m < m := by omega
  have hno := no_comp_partner_of_aniso_gt hm hgt
  exact ⟨hgt, hno.2.1, hno.2.2⟩

/-- Global factorizable Siegel intertwining family across places. -/
structure SiegelPlaceFamily (Place : Type*) where
  /-- Finite set $S$ of ramified and archimedean places. -/
  ramifiedSet : Finset Place
  /-- Local normalized intertwining ratio $\mu_v \in \mathbb{C}$ at $s_0 = (m - r)/2$. -/
  localIntertwinerVal : Place → ℂ
  /-- Siegel genus $r \ge 2$ of quasi-split $U(r, r)$. -/
  siegelGenusVal : ℕ
  /-- Primary Hermitian dimension $m$ in $r < m \le 2r$. -/
  primaryDimVal : ℕ

/-- Componentwise extensionality for `SiegelPlaceFamily`. -/
@[scoped ext] theorem SiegelPlaceFamily.ext {Place : Type*}
    {F₁ F₂ : SiegelPlaceFamily Place}
    (hram : F₁.ramifiedSet = F₂.ramifiedSet)
    (hloc : F₁.localIntertwinerVal = F₂.localIntertwinerVal)
    (hr : F₁.siegelGenusVal = F₂.siegelGenusVal)
    (hm : F₁.primaryDimVal = F₂.primaryDimVal) : F₁ = F₂ := by
  cases F₁
  cases F₂
  subst hram hloc hr hm
  rfl

/-- Admissibility of a global Siegel intertwining family. -/
def IsAdmissibleSiegelFamily {Place : Type*} (F : SiegelPlaceFamily Place) : Prop :=
  2 ≤ F.siegelGenusVal ∧
    F.siegelGenusVal < F.primaryDimVal ∧
    F.primaryDimVal ≤ 2 * F.siegelGenusVal ∧
    (∀ v : Place, v ∉ F.ramifiedSet → F.localIntertwinerVal v = 1) ∧
    (∀ v ∈ F.ramifiedSet, F.localIntertwinerVal v ≠ 0)

/-- Global restricted-product intertwining scalar $\prod^{\mathrm{fin}}_v \mu_v$. -/
noncomputable def globalSiegelIntertwiner {Place : Type*} (F : SiegelPlaceFamily Place) : ℂ :=
  ∏ᶠ v : Place, F.localIntertwinerVal v

/-- Finite-ramified reduction and nonvanishing of `globalSiegelIntertwiner`. -/
theorem finprod_siegelIntertwiner {Place : Type*} (F : SiegelPlaceFamily Place)
    (hunram : ∀ v : Place, v ∉ F.ramifiedSet → F.localIntertwinerVal v = 1) :
    globalSiegelIntertwiner F = ∏ v ∈ F.ramifiedSet, F.localIntertwinerVal v ∧
      ((∀ v ∈ F.ramifiedSet, F.localIntertwinerVal v ≠ 0) → globalSiegelIntertwiner F ≠ 0) := by
  have hfin : globalSiegelIntertwiner F = ∏ v ∈ F.ramifiedSet, F.localIntertwinerVal v := by
    dsimp [globalSiegelIntertwiner]
    refine finprod_eq_prod_of_mulSupport_subset F.localIntertwinerVal fun v hv ↦ ?_
    by_contra hnot
    exact hv (hunram v hnot)
  refine ⟨hfin, fun hnz ↦ ?_⟩
  rw [hfin]
  exact Finset.prod_ne_zero_iff.mpr hnz

/-- Local anisotropic obstruction $\mu_{v_0} = 0$ annihilates the global intertwining product. -/
theorem intertwiner_zero_of_obstructed {Place : Type*} (F : SiegelPlaceFamily Place)
    (hunram : ∀ v : Place, v ∉ F.ramifiedSet → F.localIntertwinerVal v = 1)
    {v₀ : Place} (hv₀ : v₀ ∈ F.ramifiedSet) (hobs : F.localIntertwinerVal v₀ = 0) :
    globalSiegelIntertwiner F = 0 := by
  rw [(finprod_siegelIntertwiner F hunram).1]
  exact Finset.prod_eq_zero hv₀ hobs

/-- Vanishing residue $A_{-1}(g) = 0$ implies holomorphy (finite punctured limit $H(g, s_0)$) of
$E(g, s)$ at $s = s_0$. -/
theorem yamana_holomorphy_of_zero_res {G : Type*} {E H : G → ℂ → ℂ} {s₀ : ℂ} {resE : G → ℂ}
    (hlaurent : ∀ g : G, ∀ s : ℂ, s ≠ s₀ → E g s = resE g / (s - s₀) + H g s)
    (hcont : ∀ g : G, ContinuousAt (H g) s₀) {g : G} (hzero : resE g = 0) :
    Tendsto (E g) (𝓝[≠] s₀) (𝓝 (H g s₀)) := by
  have hev : E g =ᶠ[𝓝[≠] s₀] H g := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hlaurent g s hs, hzero, zero_div, zero_add]
  exact ((hcont g).tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- **Yamana's Complementary Dichotomy** (Yamana 2011, Thms. 2.1(2) & 2.2): either $m_0 \le 2r - m$
(complementary Witt partner exists with $c_{m, r} \ne 0$) or $2r - m < m_0$ (no partner exists and
local obstruction forces $A_{-1}(g) = 0$). -/
theorem yamana_complementary_dichotomy {Place G : Type*} {r m m₀ k : ℕ}
    (hr : r < m) (hm : m ≤ 2 * r) (hk : m = m₀ + 2 * k)
    (F : SiegelPlaceFamily Place)
    (hunram : ∀ v : Place, v ∉ F.ramifiedSet → F.localIntertwinerVal v = 1)
    (resE R : G → ℂ) (hfactor : ∀ g : G, resE g = globalSiegelIntertwiner F * R g)
    (hobstr : 2 * r - m < m₀ → ∃ v₀ ∈ F.ramifiedSet, F.localIntertwinerVal v₀ = 0) :
    (m₀ ≤ 2 * r - m ∧ (∃ k' : ℕ, m₀ + 2 * k' = 2 * r - m) ∧
        ichinoYamanaConst r m hr hm ≠ 0) ∨
      (2 * r - m < m₀ ∧ (¬ ∃ k' : ℕ, m₀ + 2 * k' = 2 * r - m) ∧
        ∀ g : G, resE g = 0) := by
  by_cases hle : m₀ ≤ 2 * r - m
  · exact Or.inl ⟨hle, (exists_comp_partner_iff hm hk).mpr hle, ichinoYamanaConst_ne_zero hr hm⟩
  · have hgt : 2 * r - m < m₀ := by omega
    obtain ⟨v₀, hv₀, hval0⟩ := hobstr hgt
    have hint0 := intertwiner_zero_of_obstructed F hunram hv₀ hval0
    refine Or.inr ⟨hgt, (no_comp_partner_of_aniso_gt hm hgt).2.1, fun g ↦ ?_⟩
    rw [hfactor g, hint0, zero_mul]

/-- Genus-2 admissible Siegel place family ($r = 2, m = 3$). -/
noncomputable def genusTwoSiegelFamily : SiegelPlaceFamily ℕ :=
  { ramifiedSet := {2, 3}
    localIntertwinerVal := fun v ↦ if v = 2 then (3 / 2 : ℂ) else if v = 3 then (4 / 5 : ℂ) else 1
    siegelGenusVal := 2
    primaryDimVal := 3 }

/-- Genus-3 admissible Siegel place family ($r = 3, m = 5$). -/
noncomputable def genusThreeSiegelFamily : SiegelPlaceFamily ℕ :=
  { ramifiedSet := {2, 3, 5}
    localIntertwinerVal := fun v ↦
      if v = 2 then (5 / 3 : ℂ) else if v = 3 then (3 / 4 : ℂ) else if v = 5 then 2 else 1
    siegelGenusVal := 3
    primaryDimVal := 5 }

/-- Genus-4 boundary Siegel place family ($r = 4, m = 8$). -/
noncomputable def genusFourSiegelFamily : SiegelPlaceFamily ℕ :=
  { ramifiedSet := {2, 7}
    localIntertwinerVal := fun v ↦ if v = 2 then (7 / 4 : ℂ) else if v = 7 then (8 / 7 : ℂ) else 1
    siegelGenusVal := 4
    primaryDimVal := 8 }

/-- Locally obstructed definite $U(3, 0)$ Siegel place family ($r = 2, m = 3, \mu_1 = 0$). -/
noncomputable def obstructedAnisoSiegelFamily : SiegelPlaceFamily ℕ :=
  { ramifiedSet := {1, 2, 5}
    localIntertwinerVal := fun v ↦
      if v = 1 then 0 else if v = 2 then (3 / 2 : ℂ) else if v = 5 then (5 / 3 : ℂ) else 1
    siegelGenusVal := 2
    primaryDimVal := 3 }

/-- Ground admissibility of `genusTwoSiegelFamily`, `genusThreeSiegelFamily`, and
`genusFourSiegelFamily`. -/
theorem admissible_siegel_families :
    IsAdmissibleSiegelFamily genusTwoSiegelFamily ∧
      IsAdmissibleSiegelFamily genusThreeSiegelFamily ∧
      IsAdmissibleSiegelFamily genusFourSiegelFamily := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by norm_num [genusTwoSiegelFamily], by norm_num [genusTwoSiegelFamily],
      by norm_num [genusTwoSiegelFamily], fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · simp only [genusTwoSiegelFamily, Finset.mem_insert, Finset.mem_singleton, not_or] at hv ⊢
      simp [hv.1, hv.2]
    · simp only [genusTwoSiegelFamily, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl
      · norm_num
      · norm_num
  · refine ⟨by norm_num [genusThreeSiegelFamily], by norm_num [genusThreeSiegelFamily],
      by norm_num [genusThreeSiegelFamily], fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · simp only [genusThreeSiegelFamily, Finset.mem_insert, Finset.mem_singleton, not_or] at hv ⊢
      simp [hv.1, hv.2.1, hv.2.2]
    · simp only [genusThreeSiegelFamily, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
  · refine ⟨by norm_num [genusFourSiegelFamily], by norm_num [genusFourSiegelFamily],
      by norm_num [genusFourSiegelFamily], fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · simp only [genusFourSiegelFamily, Finset.mem_insert, Finset.mem_singleton, not_or] at hv ⊢
      simp [hv.1, hv.2]
    · simp only [genusFourSiegelFamily, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl
      · norm_num
      · norm_num

/-- Explicit global intertwining evaluations $6/5$, $5/2$, and $2$ across genera $2, 3, 4$. -/
theorem intertwiner_eval_siegel_families :
    globalSiegelIntertwiner genusTwoSiegelFamily = (6 / 5 : ℂ) ∧
      globalSiegelIntertwiner genusThreeSiegelFamily = (5 / 2 : ℂ) ∧
      globalSiegelIntertwiner genusFourSiegelFamily = (2 : ℂ) := by
  rcases admissible_siegel_families with ⟨hadm2, hadm3, hadm4⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [(finprod_siegelIntertwiner genusTwoSiegelFamily hadm2.2.2.2.1).1]
    norm_num [genusTwoSiegelFamily]
  · rw [(finprod_siegelIntertwiner genusThreeSiegelFamily hadm3.2.2.2.1).1]
    norm_num [genusThreeSiegelFamily]
  · rw [(finprod_siegelIntertwiner genusFourSiegelFamily hadm4.2.2.2.1).1]
    norm_num [genusFourSiegelFamily]

/-- Ground anisotropic-obstruction vanishing on `obstructedAnisoSiegelFamily`. -/
theorem obstructed_family_intertwiner :
    obstructedAnisoSiegelFamily.siegelGenusVal = 2 ∧
      obstructedAnisoSiegelFamily.primaryDimVal = 3 ∧
      globalSiegelIntertwiner obstructedAnisoSiegelFamily = 0 ∧
      ¬ IsAdmissibleSiegelFamily obstructedAnisoSiegelFamily := by
  have hunram : ∀ v : ℕ, v ∉ obstructedAnisoSiegelFamily.ramifiedSet →
      obstructedAnisoSiegelFamily.localIntertwinerVal v = 1 := by
    intro v hv
    simp only [obstructedAnisoSiegelFamily, Finset.mem_insert, Finset.mem_singleton,
      not_or] at hv ⊢
    simp [hv.1, hv.2.1, hv.2.2]
  have hzero : globalSiegelIntertwiner obstructedAnisoSiegelFamily = 0 :=
    intertwiner_zero_of_obstructed obstructedAnisoSiegelFamily hunram
      (v₀ := 1) (by simp [obstructedAnisoSiegelFamily]) (by simp [obstructedAnisoSiegelFamily])
  refine ⟨rfl, rfl, hzero, fun hadm ↦ ?_⟩
  have hnz := (finprod_siegelIntertwiner obstructedAnisoSiegelFamily hunram).2 hadm.2.2.2.2
  exact hnz hzero

end NumberTheory.Automorphic.ComplementaryTowerResidue
