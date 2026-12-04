module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Real
/-!
# Temperedness and Square-Integrability Transfer for Local Unitary Theta Lifts
Cartan-shell majorant calculus and temperedness / square-integrability transfer for local unitary
theta lifts between non-archimedean unitary groups `U(V_v)` and `U(W_v)` over `E_v / F_v`
(`q_v > 1`) when `dim_E V_v = m ≥ 2` and `dim_E W_v = m + e` with `e ∈ {0, 1}`:
1. **Witt ranks and split rank**: rank `m ≥ 2` vs split rank `r_V ≤ ⌊m / 2⌋`, parity, `ψ_v⁻¹`.
2. **Cartan shells and bounds**: Weyl weights `m - 1 - 2 i` over `√q_v` and `Ξ`-decay envelopes.
3. **Weil oscillator and level sets**: `E(a, b)` and `Δ(a, b) = ∑_t k_t (k_t + e)`.
4. **Tempered (`e ∈ {0, 1}`) and `L²` (`e = 0`) transfer**: tempered, `L²`, and seesaw transfer.
5. **Ground instances and sharpness**: `m = 2, 3, 4` models and `e ≥ 2` / `δ < 0` counterexamples.
## Main declarations
* `RepresentationTheory.PadicGroups.TemperedThetaTransfer.SeesawThetaPairing`
* `RepresentationTheory.PadicGroups.TemperedThetaTransfer.excessDecay_eq_levelSet_sum`
* `RepresentationTheory.PadicGroups.TemperedThetaTransfer.tempered_theta_transfer`
* `RepresentationTheory.PadicGroups.TemperedThetaTransfer.square_integrable_theta_transfer`
* `RepresentationTheory.PadicGroups.TemperedThetaTransfer.rallis_tail_fails_transfer`
* `RepresentationTheory.PadicGroups.TemperedThetaTransfer.nontempered_source_fails_transfer`
## Source correspondence
* W. T. Gan and A. Ichino (2014), *Formal degrees and local theta correspondence*,
  Invent. Math. **195**, 509-672, Lemma 5.2, Proposition 5.5, Theorem 11.1, and Theorem 14.1.
* A. Ichino and T. Ikeda (2010), *On the periods of automorphic forms on special orthogonal
  groups and the Gross-Prasad conjecture*, Geom. Funct. Anal. **19**, 1378-1425, Section 4.
-/
@[expose] public section
namespace RepresentationTheory.PadicGroups.TemperedThetaTransfer
/-! ### 1. Hermitian/Skew-Hermitian Witt Ranks and Relative Split-Rank Geometry -/
/-- Geometric invariants of an `ε`-Hermitian space `V_v` over `E_v / F_v`. -/
structure UnitaryWittRank where
  /-- Residue field cardinality `q_v` of the base non-archimedean local field `F_v`. -/
  residueCard : ℕ
  /-- Absolute `E_v`-dimension `m = dim_E V_v` of the `ε`-Hermitian space. -/
  hermitianDim : ℕ
  /-- Relative `F_v`-split rank (Witt index) `r_V` of maximal isotropic `E_v`-subspaces. -/
  wittIndex : ℕ
  /-- Non-zero `ε`-Hermitian form scaling sign (`> 0` Hermitian, `< 0` skew-Hermitian). -/
  gramSign : ℤ
/-- Extensionality for `UnitaryWittRank`. -/
theorem unitaryWittRank_ext {S1 S2 : UnitaryWittRank}
    (h1 : S1.residueCard = S2.residueCard) (h2 : S1.hermitianDim = S2.hermitianDim)
    (h3 : S1.wittIndex = S2.wittIndex) (h4 : S1.gramSign = S2.gramSign) : S1 = S2 := by
  cases S1
  cases S2
  simp_all
/-- Anisotropic kernel `E_v`-dimension `m_0 = m - 2 r_V` of `S : UnitaryWittRank`. -/
def anisotropicDim (S : UnitaryWittRank) : ℕ := S.hermitianDim - 2 * S.wittIndex
/-- Canonical positive signature dimension `p_V = m - r_V` associated to `(m, r_V)`. -/
def posSignatureDim (S : UnitaryWittRank) : ℕ := S.hermitianDim - S.wittIndex
/-- Canonical negative signature dimension `q_V = r_V` associated to `(m, r_V)`. -/
def negSignatureDim (S : UnitaryWittRank) : ℕ := S.wittIndex
/-- Trace-zero rescaling `h ↦ δ · h` flipping Hermitian and skew-Hermitian `gramSign`. -/
def flipGramSign (S : UnitaryWittRank) : UnitaryWittRank :=
  ⟨S.residueCard, S.hermitianDim, S.wittIndex, -S.gramSign⟩
/-- Trace-zero `ε`-Hermitian sign flip is strictly involutive. -/
@[scoped simp] theorem flipGramSign_involutive (S : UnitaryWittRank) :
    flipGramSign (flipGramSign S) = S := by cases S with | mk q m r g => simp [flipGramSign]
/-- Witt decomposition `2 r_V + m_0 = m` and signature identities under `2 r_V ≤ m`. -/
theorem witt_signature_identities {S : UnitaryWittRank} (hr : 2 * S.wittIndex ≤ S.hermitianDim) :
    2 * S.wittIndex + anisotropicDim S = S.hermitianDim ∧
      posSignatureDim S + negSignatureDim S = S.hermitianDim ∧
      min (posSignatureDim S) (negSignatureDim S) = S.wittIndex := by
  unfold anisotropicDim posSignatureDim negSignatureDim
  omega
/-- Relative `F_v`-split rank `⌊m / 2⌋` of a quasi-split unitary group `U(V_v)` of rank `m`. -/
def quasiSplitSplitRank : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | m + 2 => quasiSplitSplitRank m + 1
/-- Quasi-split relative split rank at `m = 0` vanishes. -/
@[scoped simp] theorem quasiSplitSplitRank_zero : quasiSplitSplitRank 0 = 0 := rfl
/-- Quasi-split relative split rank at `m = 1` vanishes. -/
@[scoped simp] theorem quasiSplitSplitRank_one : quasiSplitSplitRank 1 = 0 := rfl
/-- Two-step Witt recursion `⌊(m + 2) / 2⌋ = ⌊m / 2⌋ + 1` for quasi-split unitary split rank. -/
@[scoped simp] theorem quasiSplitSplitRank_add_two (m : ℕ) :
    quasiSplitSplitRank (m + 2) = quasiSplitSplitRank m + 1 := rfl
/-- Exact relative `F_v`-split rank `r` for even-dimensional quasi-split `U(2 r)`. -/
@[scoped simp] theorem quasiSplitSplitRank_two_mul (r : ℕ) : quasiSplitSplitRank (2 * r) = r := by
  induction r with
  | zero => rfl
  | succ k ih => rw [show 2 * (k + 1) = 2 * k + 2 by ring, quasiSplitSplitRank_add_two, ih]
/-- Exact relative `F_v`-split rank `r` for odd-dimensional quasi-split `U(2 r + 1)`. -/
@[scoped simp] theorem quasiSplitSplitRank_odd (r : ℕ) : quasiSplitSplitRank (2 * r + 1) = r := by
  induction r with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, quasiSplitSplitRank_add_two, ih]
/-- Parity-guarded halving formula `quasiSplitSplitRank m = m / 2` for even `m`. -/
theorem quasiSplitSplitRank_even_div {m : ℕ} (hm : Even m) : quasiSplitSplitRank m = m / 2 := by
  rcases hm with ⟨r, rfl⟩
  rw [show r + r = 2 * r by ring, quasiSplitSplitRank_two_mul]
  omega
/-- Parity-guarded split-rank transition across `2 r`, `2 r + 1`, and `(2 r + 1) + 1`. -/
theorem quasiSplitSplitRank_parity (r : ℕ) :
    quasiSplitSplitRank (2 * r + 0) = r ∧ quasiSplitSplitRank (2 * r + 1) = r ∧
      quasiSplitSplitRank ((2 * r + 1) + 1) = r + 1 := by
  refine ⟨by simp, quasiSplitSplitRank_odd r, ?_⟩
  rw [show (2 * r + 1) + 1 = 2 * (r + 1) by ring, quasiSplitSplitRank_two_mul]
/-- Twice `quasiSplitSplitRank m` lies in `[m - 1, m]`. -/
theorem two_mul_quasiSplitSplitRank_bounds (m : ℕ) :
    2 * quasiSplitSplitRank m ≤ m ∧ m ≤ 2 * quasiSplitSplitRank m + 1 := by
  induction m using quasiSplitSplitRank.induct with
  | case1 => decide
  | case2 => decide
  | case3 k ih =>
    rw [quasiSplitSplitRank_add_two]
    omega
/-- Signature split-rank bound `min(p, q) ≤ quasiSplitSplitRank (p + q)` and quasi-split iff. -/
theorem signature_splitRank_le_and_eq_iff (p q : ℕ) : min p q ≤ quasiSplitSplitRank (p + q) ∧
      (min p q = quasiSplitSplitRank (p + q) ↔ |(p : ℤ) - (q : ℤ)| ≤ 1) := by
  have hb := two_mul_quasiSplitSplitRank_bounds (p + q)
  rw [abs_le]
  omega
/-- Well-formedness of `UnitaryWittRank`: `q_v > 1`, `m ≥ 2`, `1 ≤ r_V`, `2 r_V ≤ m`, `ε ≠ 0`. -/
def IsWellFormedWittRank (S : UnitaryWittRank) : Prop :=
  1 < S.residueCard ∧ 2 ≤ S.hermitianDim ∧ 1 ≤ S.wittIndex ∧
    2 * S.wittIndex ≤ S.hermitianDim ∧ S.gramSign ≠ 0
/-- Quasi-split condition on `UnitaryWittRank`: well-formedness with maximal Witt index. -/
def IsQuasiSplitWittRank (S : UnitaryWittRank) : Prop :=
  IsWellFormedWittRank S ∧ S.wittIndex = quasiSplitSplitRank S.hermitianDim
/-- Characterization of `IsQuasiSplitWittRank` via anisotropic kernel dimension `m_0 ≤ 1`. -/
theorem isQuasiSplitWittRank_iff {S : UnitaryWittRank} (hS : IsWellFormedWittRank S) :
    IsQuasiSplitWittRank S ↔ anisotropicDim S ≤ 1 := by
  unfold IsQuasiSplitWittRank anisotropicDim
  have hb := two_mul_quasiSplitSplitRank_bounds S.hermitianDim
  have hr := hS.2.2.2.1
  exact ⟨fun h ↦ by omega, fun hle ↦ ⟨hS, by omega⟩⟩
/-- Ground Hermitian quasi-split rank-2 space `U(1, 1)` at `q_v = 3`. -/
def hermitianU11 : UnitaryWittRank := ⟨3, 2, 1, 5⟩
/-- Ground skew-Hermitian quasi-split rank-2 space `U(1, 1)` at `q_v = 3`. -/
def skewHermitianU11 : UnitaryWittRank := ⟨3, 2, 1, -5⟩
/-- Ground Hermitian quasi-split rank-3 space `U(2, 1)` at `q_v = 5`. -/
def hermitianU21 : UnitaryWittRank := ⟨5, 3, 1, 2⟩
/-- Ground non-quasi-split skew-Hermitian rank-4 space `U(3, 1)` at `q_v = 5` (split rank `1`). -/
def skewHermitianU31 : UnitaryWittRank := ⟨5, 4, 1, -2⟩
/-- Ground Hermitian quasi-split rank-4 space `U(2, 2)` at `q_v = 7` (split rank `2`). -/
def hermitianU22 : UnitaryWittRank := ⟨7, 4, 2, 3⟩
/-- Ground skew-Hermitian quasi-split rank-4 space `U(2, 2)` at `q_v = 7` (split rank `2`). -/
def skewHermitianU22 : UnitaryWittRank := ⟨7, 4, 2, -3⟩
/-- Ground skew-Hermitian Rallis-tail rank-4 space `U(2, 2)` at `q_v = 3` (`e = 2` over `m = 2`). -/
def skewHermitianRallisU22 : UnitaryWittRank := ⟨3, 4, 2, -4⟩
/-- Ground degenerate-residue space (`q_v = 1`) refuting `IsWellFormedWittRank`. -/
def degenerateResidueSpace : UnitaryWittRank := ⟨1, 5, 2, 6⟩
/-- Ground verification of `IsQuasiSplitWittRank` for `m = 2` and `m = 3` model spaces. -/
theorem ground_quasiSplit_low_ranks :
    IsQuasiSplitWittRank hermitianU11 ∧ IsQuasiSplitWittRank skewHermitianU11 ∧
      IsQuasiSplitWittRank hermitianU21 :=
  ⟨⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by decide⟩⟩
/-- Ground verification of `IsQuasiSplitWittRank` for rank-4 `U(2, 2)` model spaces. -/
theorem ground_quasiSplit_rank_four :
    IsQuasiSplitWittRank hermitianU22 ∧ IsQuasiSplitWittRank skewHermitianU22 ∧
      IsQuasiSplitWittRank skewHermitianRallisU22 :=
  ⟨⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by decide⟩,
    ⟨⟨by decide, by decide, by decide, by decide, by decide⟩, by decide⟩⟩
/-- Ground split-rank drop on `skewHermitianU31` and refutation on `degenerateResidueSpace`. -/
theorem ground_nonQuasiSplit_wittRank :
    IsWellFormedWittRank skewHermitianU31 ∧ ¬ IsQuasiSplitWittRank skewHermitianU31 ∧
      skewHermitianU31.wittIndex < quasiSplitSplitRank skewHermitianU31.hermitianDim ∧
      ¬ IsWellFormedWittRank degenerateResidueSpace ∧
      ¬ IsQuasiSplitWittRank degenerateResidueSpace :=
  ⟨⟨by decide, by decide, by decide, by decide, by decide⟩,
    fun h ↦ absurd h.2 (by decide), by decide,
    fun h ↦ absurd h.1 (by decide), fun h ↦ absurd h.1.1 (by decide)⟩
/-! ### 2. Cartan Shells, Weyl Modulus Exponents, and Harish-Chandra Bounds -/
/-- Half-residue scaling base `√q_v` over `ℝ`, avoiding half-integer exponent truncation. -/
noncomputable def halfResidueScale (q : ℕ) : ℝ := Real.sqrt (q : ℝ)
/-- Positivity `0 < √q_v` whenever `1 < q_v`. -/
theorem halfResidueScale_pos {q : ℕ} (hq : 1 < q) : 0 < halfResidueScale q :=
  Real.sqrt_pos.mpr (by exact_mod_cast lt_trans zero_lt_one hq)
/-- Strict inequality `1 < √q_v` whenever `1 < q_v`. -/
theorem one_lt_halfResidueScale {q : ℕ} (hq : 1 < q) : 1 < halfResidueScale q := by
  unfold halfResidueScale
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast hq)
/-- Squaring `halfResidueScale q` recovers `(q : ℝ)` for every `q : ℕ`. -/
@[scoped simp] theorem sq_halfResidueScale (q : ℕ) : halfResidueScale q ^ 2 = (q : ℝ) :=
  Real.sq_sqrt (Nat.cast_nonneg q)
/-- Exact evaluation of even negative powers `(√q_v)^{-2 c a} = ((q_v^c)^a)⁻¹` for `1 < q_v`. -/
theorem halfResidueScale_rpow_neg_even {q : ℕ} (hq : 1 < q) (c a : ℕ) :
    halfResidueScale q ^ (-((2 * c : ℕ) : ℝ) * (a : ℝ)) = (((q : ℝ) ^ c) ^ a)⁻¹ := by
  have hnn : 0 ≤ halfResidueScale q := le_of_lt (halfResidueScale_pos hq)
  have hexp : -((2 * c : ℕ) : ℝ) * (a : ℝ) = -((2 * (c * a) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hexp, Real.rpow_neg hnn, Real.rpow_natCast, pow_mul, sq_halfResidueScale, pow_mul]
/-- Unitary Weyl half-sum root coefficient `2 ρ_{U(m), i} = m - 1 - 2 i ∈ ℤ` at coordinate `i`. -/
def weylHalfSumCoeff (m i : ℕ) : ℤ := (m : ℤ) - 1 - 2 * (i : ℤ)
/-- Every active Cartan coordinate `i < r_V` with `2 r_V ≤ m` has positive Weyl weight `≥ 1`. -/
theorem one_le_weylHalfSumCoeff {m r i : ℕ} (hr : 2 * r ≤ m) (hi : i < r) :
    1 ≤ weylHalfSumCoeff m i := by
  unfold weylHalfSumCoeff
  omega
/-- Cartan shell `ℓ¹`-norm `‖a‖ = ∑_{i < r} a_i` on `Fin r → ℕ`. -/
def shellNorm (r : ℕ) (a : Fin r → ℕ) : ℕ := ∑ i : Fin r, a i
/-- Vanishing Cartan shell `0 : Fin r → ℕ` has norm `0`. -/
@[scoped simp] theorem shellNorm_zero (r : ℕ) : shellNorm r 0 = 0 := by simp [shellNorm]
/-- Every individual Cartan coordinate `a_i` is bounded above by `shellNorm r a`. -/
theorem coord_le_shellNorm {r : ℕ} (a : Fin r → ℕ) (i : Fin r) : a i ≤ shellNorm r a :=
  Finset.single_le_sum (fun j _ ↦ Nat.zero_le (a j)) (Finset.mem_univ i)
/-- For an antitone dominant shell `a_0 ≥ … ≥ a_{r-1}`, `shellNorm r a ≤ r * a_0`. -/
theorem shellNorm_le_mul_head {r : ℕ} {a : Fin r → ℕ} (hr : 1 ≤ r) (ha : Antitone a) :
    shellNorm r a ≤ r * a ⟨0, hr⟩ := by
  calc
    ∑ i : Fin r, a i ≤ ∑ _i : Fin r, a ⟨0, hr⟩ :=
      Finset.sum_le_sum fun i _ ↦ ha (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
    _ = r * a ⟨0, hr⟩ := by simp
/-- Unitary Weyl modulus pairing `⟨2 ρ_{U(m)}, a⟩ = ∑_{i < r} (m - 1 - 2 i) a_i ∈ ℤ`. -/
def weylShellExponent (m r : ℕ) (a : Fin r → ℕ) : ℤ :=
  ∑ i : Fin r, weylHalfSumCoeff m i.1 * (a i : ℤ)
/-- Weyl shell exponent at the identity Cartan shell `0 : Fin r → ℕ` vanishes. -/
@[scoped simp] theorem weylShellExponent_zero (m r : ℕ) : weylShellExponent m r 0 = 0 := by
  simp [weylShellExponent]
/-- Sum of unitary Weyl half-sum coefficients across `r` split coordinates equals `r (m - r)`. -/
theorem sum_weylHalfSumCoeff_eq (m r : ℕ) :
    (∑ i : Fin r, weylHalfSumCoeff m i.1) = (r : ℤ) * ((m : ℤ) - (r : ℤ)) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    unfold weylHalfSumCoeff
    push_cast
    ring
/-- Haar Cartan-shell volume weight `(√q_v)^{2 ⟨2 ρ_{U(m)}, a⟩} = q_v^{⟨2 ρ_{U(m)}, a⟩}`. -/
noncomputable def cartanVolumeWeight (q m r : ℕ) (a : Fin r → ℕ) : ℝ :=
  halfResidueScale q ^ ((2 * weylShellExponent m r a : ℤ) : ℝ)
/-- Harish-Chandra spherical `Ξ_{U(m)}`-majorant `(1 + ‖a‖)^deg · (√q_v)^{-⟨2 ρ_{U(m)}, a⟩}`. -/
noncomputable def xiShellDecay (q m r deg : ℕ) (a : Fin r → ℕ) : ℝ :=
  (1 + (shellNorm r a : ℝ)) ^ deg * halfResidueScale q ^ (-(weylShellExponent m r a : ℝ))
/-- Exact critical `L²` cancellation `cartanVolumeWeight * (xiShellDecay)^2 = (1 + ‖a‖)^{2 deg}`. -/
theorem cartanVolume_mul_sq_xiShellDecay {q : ℕ} (hq : 1 < q) (m r deg : ℕ) (a : Fin r → ℕ) :
    cartanVolumeWeight q m r a * (xiShellDecay q m r deg a) ^ 2 =
      (1 + (shellNorm r a : ℝ)) ^ (2 * deg) := by
  unfold cartanVolumeWeight xiShellDecay
  have hpos := halfResidueScale_pos hq
  rw [mul_pow, ← Real.rpow_natCast (halfResidueScale q ^ _) 2, ← Real.rpow_mul (le_of_lt hpos),
    mul_left_comm, ← Real.rpow_add hpos]
  have hzero : ((2 * weylShellExponent m r a : ℤ) : ℝ) +
      -(weylShellExponent m r a : ℝ) * ((2 : ℕ) : ℝ) = 0 := by
    push_cast
    ring
  rw [hzero, Real.rpow_zero, mul_one, ← pow_mul, mul_comm deg 2]
/-- Matrix-coefficient decay envelope on `U(V_v)` recording leading constant, polynomial degree,
spectral decay margin beyond `Ξ_{U(V)}`, and explicit dominant-ray profile `shellEnvelope`. -/
structure CartanMatrixBound where
  /-- Overall positive matrix-coefficient majorant constant `C > 0`. -/
  leadConst : ℝ
  /-- Spherical polynomial growth degree `N` in `(1 + ‖a‖)^N`. -/
  polyDegree : ℕ
  /-- Exponential decay margin `δ ∈ ℝ` beyond `Ξ_{U(V)}` in half-residue units `√q_v`. -/
  decayMargin : ℝ
  /-- Explicit non-negative radial matrix-coefficient profile `a ↦ |⟨π_v(ϖ^a) v_1, v_2⟩|`. -/
  shellEnvelope : ℕ → ℝ
/-- Extensionality for `CartanMatrixBound`. -/
theorem cartanMatrixBound_ext {B1 B2 : CartanMatrixBound}
    (h1 : B1.leadConst = B2.leadConst) (h2 : B1.polyDegree = B2.polyDegree)
    (h3 : B1.decayMargin = B2.decayMargin) (h4 : B1.shellEnvelope = B2.shellEnvelope) :
    B1 = B2 := by
  cases B1
  cases B2
  simp_all
/-- Harish-Chandra temperedness condition for `CartanMatrixBound` relative to `S`. -/
def IsTemperedMatrixBound (S : UnitaryWittRank) (B : CartanMatrixBound) : Prop :=
  0 < B.leadConst ∧ 0 ≤ B.decayMargin ∧ ∀ a : ℕ, 0 ≤ B.shellEnvelope a ∧
    B.shellEnvelope a ≤ B.leadConst * (1 + (a : ℝ)) ^ B.polyDegree *
      halfResidueScale S.residueCard ^
        (-(B.decayMargin + (weylHalfSumCoeff S.hermitianDim 0 : ℝ)) * (a : ℝ))
/-- Square-integrable (discrete-series) matrix-coefficient condition (`δ > 0` beyond `Ξ_{U(V)}`). -/
def IsDiscreteSeriesBound (S : UnitaryWittRank) (B : CartanMatrixBound) : Prop :=
  IsTemperedMatrixBound S B ∧ 0 < B.decayMargin
/-- Ground discrete-series matrix bound at `m = 2, q_v = 3` (`U(1, 1)`), with `δ = 1`. -/
noncomputable def discreteRankTwoBound : CartanMatrixBound :=
  ⟨2, 3, 1, fun a ↦ 2 * (((3 : ℝ) ^ 1) ^ a)⁻¹⟩
/-- Ground discrete-series matrix bound at `m = 3, q_v = 5` (`U(2, 1)`), with `δ = 2`. -/
noncomputable def discreteRankThreeBound : CartanMatrixBound :=
  ⟨5, 4, 2, fun a ↦ 5 * (1 + (a : ℝ)) * (((5 : ℝ) ^ 2) ^ a)⁻¹⟩
/-- Ground discrete-series matrix bound at `m = 4, q_v = 7` (`U(2, 2)`), with `δ = 3`. -/
noncomputable def discreteRankFourBound : CartanMatrixBound :=
  ⟨7, 5, 3, fun a ↦ 7 * (1 + (a : ℝ)) ^ 2 * (((7 : ℝ) ^ 3) ^ a)⁻¹⟩
/-- Ground non-tempered Langlands matrix bound at `m = 2, q_v = 3` with `δ = -2 < 0`. -/
noncomputable def nontemperedLanglandsBound : CartanMatrixBound :=
  ⟨4, 6, -2, fun a ↦ 4 * (3 : ℝ) ^ a⟩
private lemma isDiscreteSeriesBound_of_even {S : UnitaryWittRank} {B : CartanMatrixBound}
    (hq : 1 < S.residueCard) (hC : 0 < B.leadConst) (hδ : 0 < B.decayMargin)
    (c d : ℕ) (hd : d ≤ B.polyDegree)
    (hc : -(B.decayMargin + (weylHalfSumCoeff S.hermitianDim 0 : ℝ)) = -((2 * c : ℕ) : ℝ))
    (henv : ∀ a : ℕ, B.shellEnvelope a =
      B.leadConst * (1 + (a : ℝ)) ^ d * (((S.residueCard : ℝ) ^ c) ^ a)⁻¹) :
    IsDiscreteSeriesBound S B := by
  refine ⟨⟨hC, le_of_lt hδ, fun a ↦ ?_⟩, hδ⟩
  rw [henv a, hc, halfResidueScale_rpow_neg_even hq c a]
  have hp := pow_le_pow_right₀ (le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) a)) hd
  exact ⟨by positivity,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (le_of_lt hC)) (by positivity)⟩
/-- Ground satisfaction of `IsTemperedMatrixBound` and `IsDiscreteSeriesBound` at `m = 2, 3, 4`. -/
theorem ground_discreteSeries_bounds : IsTemperedMatrixBound hermitianU11 discreteRankTwoBound ∧
      IsDiscreteSeriesBound hermitianU11 discreteRankTwoBound ∧
      IsDiscreteSeriesBound hermitianU21 discreteRankThreeBound ∧
      IsDiscreteSeriesBound hermitianU22 discreteRankFourBound := by
  have h2 := isDiscreteSeriesBound_of_even (S := hermitianU11) (B := discreteRankTwoBound)
    (by decide) (by norm_num [discreteRankTwoBound]) (by norm_num [discreteRankTwoBound])
    1 0 (by decide) (by norm_num [discreteRankTwoBound, weylHalfSumCoeff, hermitianU11])
    (fun a ↦ by simp [discreteRankTwoBound, hermitianU11])
  exact ⟨h2.1, h2, isDiscreteSeriesBound_of_even (by decide) (by norm_num [discreteRankThreeBound])
      (by norm_num [discreteRankThreeBound]) 2 1 (by decide)
      (by norm_num [discreteRankThreeBound, weylHalfSumCoeff, hermitianU21])
      (fun a ↦ by simp [discreteRankThreeBound, hermitianU21]),
    isDiscreteSeriesBound_of_even (by decide) (by norm_num [discreteRankFourBound])
      (by norm_num [discreteRankFourBound]) 3 2 (by decide)
      (by norm_num [discreteRankFourBound, weylHalfSumCoeff, hermitianU22])
      (fun a ↦ by simp [discreteRankFourBound, hermitianU22])⟩
/-- Ground refutation of tempered and discrete-series bounds on `nontemperedLanglandsBound`. -/
theorem not_tempered_nontemperedBound :
    ¬ IsTemperedMatrixBound hermitianU11 nontemperedLanglandsBound ∧
      ¬ IsDiscreteSeriesBound hermitianU11 nontemperedLanglandsBound :=
  ⟨fun h ↦ by norm_num [IsTemperedMatrixBound, nontemperedLanglandsBound] at h, fun h ↦ by
      norm_num [IsDiscreteSeriesBound, IsTemperedMatrixBound, nontemperedLanglandsBound] at h⟩
/-- Ground positivity and strict distinctness of all four `shellEnvelope` functions at `a = 1`. -/
theorem ground_shellEnvelope_strict_mono : 0 < discreteRankFourBound.shellEnvelope 1 ∧
      discreteRankFourBound.shellEnvelope 1 < discreteRankThreeBound.shellEnvelope 1 ∧
      discreteRankThreeBound.shellEnvelope 1 < discreteRankTwoBound.shellEnvelope 1 ∧
      discreteRankTwoBound.shellEnvelope 1 < nontemperedLanglandsBound.shellEnvelope 1 :=
  ⟨by norm_num [discreteRankFourBound],
    by norm_num [discreteRankFourBound, discreteRankThreeBound],
    by norm_num [discreteRankThreeBound, discreteRankTwoBound],
    by norm_num [discreteRankTwoBound, nontemperedLanglandsBound]⟩
/-! ### 3. Schwartz-Weil Oscillator Kernel and All-Rank Level-Set Master Identity -/
/-- Bundled local theta-lift pairing configuration combining opposite-sign `ε`-Hermitian spaces,
a source `CartanMatrixBound`, Schwartz scale, Iwahori depth, and character slope `psiSlope`. -/
structure SeesawThetaPairing where
  /-- Source `ε_V`-Hermitian space `V_v` of the unitary dual pair. -/
  sourceSpace : UnitaryWittRank
  /-- Target `ε_W`-Hermitian space `W_v` of opposite `ε`-sign (`ε_V ε_W < 0`). -/
  targetSpace : UnitaryWittRank
  /-- Matrix-coefficient decay bound for the source representation `π_v` on `U(V_v)`. -/
  sourceBound : CartanMatrixBound
  /-- Overall Schwartz-Weil normalization constant `C_Φ > 0`. -/
  schwartzScale : ℝ
  /-- Lattice congruence depth `d_Φ ∈ ℕ` of the Bruhat-Schwartz test function `Φ`. -/
  iwahoriDepth : ℕ
  /-- Non-zero integer slope `c` indexing the additive Weil character `ψ_{v, c}`. -/
  psiSlope : ℤ
/-- Extensionality for `SeesawThetaPairing`. -/
theorem seesawThetaPairing_ext {T1 T2 : SeesawThetaPairing}
    (h1 : T1.sourceSpace = T2.sourceSpace) (h2 : T1.targetSpace = T2.targetSpace)
    (h3 : T1.sourceBound = T2.sourceBound) (h4 : T1.schwartzScale = T2.schwartzScale)
    (h5 : T1.iwahoriDepth = T2.iwahoriDepth) (h6 : T1.psiSlope = T2.psiSlope) : T1 = T2 := by
  cases T1
  cases T2
  simp_all
/-- Signed rank excess `e = dim_E W_v - dim_E V_v ∈ ℤ` of a `SeesawThetaPairing`. -/
def pairingRankExcessZ (T : SeesawThetaPairing) : ℤ :=
  (T.targetSpace.hermitianDim : ℤ) - (T.sourceSpace.hermitianDim : ℤ)
/-- Contragredient additive-character twist `ψ_{v, c} ↦ ψ_{v, -c} = ψ_{v, c}⁻¹` on `T`. -/
def contragredientPairing (T : SeesawThetaPairing) : SeesawThetaPairing :=
  ⟨T.sourceSpace, T.targetSpace, T.sourceBound, T.schwartzScale, T.iwahoriDepth, -T.psiSlope⟩
/-- Seesaw dual-pair swap `(V_v, W_v) ↦ (δ W_v, δ⁻¹ V_v)` flipping `gramSign` on both spaces. -/
def seesawSwapPairing (T : SeesawThetaPairing) : SeesawThetaPairing :=
  ⟨flipGramSign T.targetSpace, flipGramSign T.sourceSpace, T.sourceBound,
    T.schwartzScale, T.iwahoriDepth, T.psiSlope⟩
/-- Action of `contragredientPairing` on `psiSlope`, inverting `ψ_{v, c}` to `ψ_{v, -c}`. -/
@[scoped simp] theorem contragredientPairing_psiSlope (T : SeesawThetaPairing) :
    (contragredientPairing T).psiSlope = -T.psiSlope := rfl
/-- Involutivity of `contragredientPairing`. -/
@[scoped simp] theorem contragredientPairing_involutive (T : SeesawThetaPairing) :
    contragredientPairing (contragredientPairing T) = T := by
  cases T with | mk s w b c d p => simp [contragredientPairing]
/-- Involutivity of `seesawSwapPairing`. -/
@[scoped simp] theorem seesawSwapPairing_involutive (T : SeesawThetaPairing) :
    seesawSwapPairing (seesawSwapPairing T) = T := by
  cases T with | mk s w b c d p => simp [seesawSwapPairing]
/-- Commutativity of seesaw swap and contragredient character inversion. -/
theorem seesawSwap_contragredient_comm (T : SeesawThetaPairing) :
    seesawSwapPairing (contragredientPairing T) = contragredientPairing (seesawSwapPairing T) :=
  rfl
/-- Negation of `pairingRankExcessZ` under `seesawSwapPairing`. -/
@[scoped simp] theorem pairingRankExcessZ_seesawSwap (T : SeesawThetaPairing) :
    pairingRankExcessZ (seesawSwapPairing T) = -pairingRankExcessZ T := by
  unfold pairingRankExcessZ seesawSwapPairing flipGramSign
  dsimp
  ring
/-- Opposite-sign `ε`-Hermitian reductive dual-pair compatibility over a common local field. -/
def AreDualWittSpaces (S W : UnitaryWittRank) : Prop :=
  IsWellFormedWittRank S ∧ IsWellFormedWittRank W ∧
    W.residueCard = S.residueCard ∧ S.gramSign * W.gramSign < 0
/-- Well-formedness of a unitary reductive dual pairing: dual Witt spaces, `C_Φ > 0`, `c ≠ 0`. -/
def IsWellFormedDualPairing (T : SeesawThetaPairing) : Prop :=
  AreDualWittSpaces T.sourceSpace T.targetSpace ∧ 0 < T.schwartzScale ∧ T.psiSlope ≠ 0
/-- Nearly-equal-rank Gan-Ichino regime `dim_E W_v = dim_E V_v + e` with `e ∈ {0, 1}`, `1 ≤ d_Φ`. -/
def IsNearlyEqualRankPairing (T : SeesawThetaPairing) : Prop :=
  IsWellFormedDualPairing T ∧ 1 ≤ T.iwahoriDepth ∧
    (pairingRankExcessZ T = 0 ∨ pairingRankExcessZ T = 1)
/-- Equal-rank Gan-Ichino regime `dim_E W_v = dim_E V_v = m ≥ 2` (`e = 0`) with `1 ≤ d_Φ`. -/
def IsEqualRankPairing (T : SeesawThetaPairing) : Prop :=
  IsWellFormedDualPairing T ∧ 1 ≤ T.iwahoriDepth ∧ pairingRankExcessZ T = 0
/-- Equal-rank dual pairings belong to the nearly-equal-rank Gan-Ichino regime. -/
theorem isNearlyEqualPairing_of_equal {T : SeesawThetaPairing}
    (hT : IsEqualRankPairing T) : IsNearlyEqualRankPairing T := ⟨hT.1, hT.2.1, Or.inl hT.2.2⟩
/-- Contragredient character twist `ψ_v ↦ ψ_v⁻¹` preserves `IsNearlyEqualRankPairing`. -/
theorem nearlyEqualPairing_contragredient {T : SeesawThetaPairing}
    (hT : IsNearlyEqualRankPairing T) : IsNearlyEqualRankPairing (contragredientPairing T) := by
  rcases hT with ⟨⟨hDW, hsc, hpsi⟩, hd, he⟩
  exact ⟨⟨hDW, hsc, neg_ne_zero.mpr hpsi⟩, hd, he⟩
/-- Seesaw dual-pair swap `(V_v, W_v) ↦ (δ W_v, δ⁻¹ V_v)` preserves `IsEqualRankPairing`. -/
theorem isEqualRankPairing_seesawSwap {T : SeesawThetaPairing}
    (hT : IsEqualRankPairing T) : IsEqualRankPairing (seesawSwapPairing T) := by
  rcases hT with ⟨⟨⟨hS, hW, hq, hgram⟩, hsc, hpsi⟩, hd, he⟩
  have hflip : ∀ {U : UnitaryWittRank}, IsWellFormedWittRank U →
      IsWellFormedWittRank (flipGramSign U) :=
    fun ⟨u1, u2, u3, u4, u5⟩ ↦ ⟨u1, u2, u3, u4, neg_ne_zero.mpr u5⟩
  refine ⟨⟨⟨hflip hW, hflip hS, hq.symm, ?_⟩, hsc, hpsi⟩, hd, ?_⟩
  · dsimp [seesawSwapPairing, flipGramSign]
    nlinarith
  · rw [pairingRankExcessZ_seesawSwap, he, neg_zero]
/-- Schwartz-Weil lattice-depth prefactor `C_Φ · q_v^{d_Φ}` accounting for congruence depth. -/
def weilOscillatorPrefactor (T : SeesawThetaPairing) : ℝ :=
  T.schwartzScale * (T.sourceSpace.residueCard : ℝ) ^ T.iwahoriDepth
/-- Joint Cartan-shell Schwartz-Weil oscillator decay exponent `E(a, b) ∈ ℤ` on `A_V^+ × A_W^+`. -/
def weilOscillatorExponent (S W : UnitaryWittRank)
    (a : Fin S.wittIndex → ℕ) (b : Fin W.wittIndex → ℕ) : ℤ :=
  2 * (∑ i : Fin S.wittIndex, ∑ j : Fin W.wittIndex, (max (a i) (b j) : ℤ)) +
    (anisotropicDim W : ℤ) * (shellNorm S.wittIndex a : ℤ) +
    (anisotropicDim S : ℤ) * (shellNorm W.wittIndex b : ℤ)
/-- Seesaw swap symmetry `E_{W, S}(b, a) = E_{S, W}(a, b)` of `weilOscillatorExponent`. -/
theorem weilOscillatorExponent_swap (S W : UnitaryWittRank)
    (a : Fin S.wittIndex → ℕ) (b : Fin W.wittIndex → ℕ) :
    weilOscillatorExponent W S b a = weilOscillatorExponent S W a b := by
  unfold weilOscillatorExponent
  rw [Finset.sum_comm]
  have hmax : (∑ i : Fin S.wittIndex, ∑ j : Fin W.wittIndex, (max (b j) (a i) : ℤ)) =
      ∑ i : Fin S.wittIndex, ∑ j : Fin W.wittIndex, (max (a i) (b j) : ℤ) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ max_comm _ _
  rw [hmax]
  ring
/-- At `b = 0`, `weilOscillatorExponent S W a 0 = (dim_E W_v) · ‖a‖` under `2 r_W ≤ dim_E W_v`. -/
theorem weilOscillatorExponent_zero_right {S W : UnitaryWittRank}
    (hW : 2 * W.wittIndex ≤ W.hermitianDim) (a : Fin S.wittIndex → ℕ) :
    weilOscillatorExponent S W a 0 = (W.hermitianDim : ℤ) * (shellNorm S.wittIndex a : ℤ) := by
  unfold weilOscillatorExponent shellNorm
  have hwitt : (W.hermitianDim : ℤ) = 2 * (W.wittIndex : ℤ) + (anisotropicDim W : ℤ) := by
    exact_mod_cast (witt_signature_identities hW).1.symm
  have hmax : ∀ i : Fin S.wittIndex, max (a i : ℤ) 0 = (a i : ℤ) :=
    fun i ↦ max_eq_left (Nat.cast_nonneg (a i))
  simp only [Pi.zero_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_zero, mul_zero, add_zero, Nat.cast_sum, hmax]
  rw [← Finset.mul_sum, hwitt]
  ring
/-- At `a = 0`, `weilOscillatorExponent S W 0 b = (dim_E V_v) · ‖b‖` under `2 r_V ≤ dim_E V_v`. -/
theorem weilOscillatorExponent_zero_left {S W : UnitaryWittRank}
    (hS : 2 * S.wittIndex ≤ S.hermitianDim) (b : Fin W.wittIndex → ℕ) :
    weilOscillatorExponent S W 0 b = (S.hermitianDim : ℤ) * (shellNorm W.wittIndex b : ℤ) := by
  rw [← weilOscillatorExponent_swap, weilOscillatorExponent_zero_right hS]
/-- Schwartz-Weil oscillator Cartan-shell kernel `C_Φ q_v^{d_Φ} (√q_v)^{-E(a, b)}`. -/
noncomputable def weilOscillatorKernel (T : SeesawThetaPairing)
    (a : Fin T.sourceSpace.wittIndex → ℕ) (b : Fin T.targetSpace.wittIndex → ℕ) : ℝ :=
  weilOscillatorPrefactor T * halfResidueScale T.sourceSpace.residueCard ^
    (-(weilOscillatorExponent T.sourceSpace T.targetSpace a b : ℝ))
/-- Excess decay exponent `Δ(a, b) = E(a, b) - ⟨2 ρ_{U(V)}, a⟩ - ⟨2 ρ_{U(W)}, b⟩ ∈ ℤ`. -/
def excessDecayExponent (S W : UnitaryWittRank)
    (a : Fin S.wittIndex → ℕ) (b : Fin W.wittIndex → ℕ) : ℤ :=
  weilOscillatorExponent S W a b - weylShellExponent S.hermitianDim S.wittIndex a -
    weylShellExponent W.hermitianDim W.wittIndex b
/-- Level-set multiplicity `A_t(x) = #{i < r | t < x_i} ∈ ℤ` of a Cartan shell above `t`. -/
def aboveCount (r : ℕ) (x : Fin r → ℕ) (t : ℕ) : ℤ := ∑ i : Fin r, if t < x i then (1 : ℤ) else 0
private lemma sum_indicator_lt_eq {u M : ℕ} (hu : u ≤ M) :
    (∑ t ∈ Finset.range M, if t < u then (1 : ℤ) else 0) = (u : ℤ) := by
  have hflt : (Finset.range M).filter (fun t ↦ t < u) = Finset.range u := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hflt]
  simp
private lemma abs_sub_eq_sum_sq_indicator {u v M : ℕ} (hu : u ≤ M) (hv : v ≤ M) :
    |(u : ℤ) - (v : ℤ)| = ∑ t ∈ Finset.range M,
      ((if t < u then (1 : ℤ) else 0) - (if t < v then (1 : ℤ) else 0)) ^ 2 := by
  have hterm : ∀ t : ℕ, ((if t < u then (1 : ℤ) else 0) - (if t < v then (1 : ℤ) else 0)) ^ 2 =
      (if t < u then 1 else 0) + (if t < v then 1 else 0) - 2 * (if t < min u v then 1 else 0) := by
    intro t
    by_cases htu : t < u
    · by_cases htv : t < v
      · simp [htu, htv, lt_min htu htv]
      · simp [htu, htv]
    · simp [htu]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_indicator_lt_eq hu,
    sum_indicator_lt_eq hv, sum_indicator_lt_eq (le_trans (min_le_left u v) hu)]
  rcases le_total u v with huv | hvu
  · rw [min_eq_left huv, abs_of_nonpos (by omega)]
    omega
  · rw [min_eq_right hvu, abs_of_nonneg (by omega)]
    omega
private lemma sum_pairs_abs_antitone {r : ℕ} {x : Fin r → ℕ} (hx : Antitone x) :
    (∑ i : Fin r, ∑ i' : Fin r, |(x i : ℤ) - (x i' : ℤ)|) =
      2 * ∑ i : Fin r, ((r : ℤ) - 1 - 2 * (i.1 : ℤ)) * (x i : ℤ) := by
  induction r with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.sum_univ_castSucc]
    have h1 : ∀ i : Fin k,
        |(x i.castSucc : ℤ) - (x (Fin.last k) : ℤ)| = (x i.castSucc : ℤ) - (x (Fin.last k) : ℤ) :=
      fun i ↦ abs_of_nonneg (by
        have hle := hx (Fin.le_last i.castSucc)
        omega)
    have h2 : ∀ i : Fin k,
        |(x (Fin.last k) : ℤ) - (x i.castSucc : ℤ)| = (x i.castSucc : ℤ) - (x (Fin.last k) : ℤ) :=
      fun i ↦ by rw [abs_sub_comm, h1 i]
    simp_rw [h1, h2, sub_self, abs_zero, add_zero]
    rw [Finset.sum_add_distrib, ih fun _ _ hij ↦ hx (Fin.castSucc_le_castSucc_iff.mpr hij)]
    simp only [Fin.val_castSucc, Fin.val_last, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlin : (∑ p : Fin k, (((k + 1 : ℕ) : ℤ) - 1 - 2 * (p.1 : ℤ)) * (x p.castSucc : ℤ)) =
        (∑ p : Fin k, ((k : ℤ) - 1 - 2 * (p.1 : ℤ)) * (x p.castSucc : ℤ)) +
          ∑ p : Fin k, (x p.castSucc : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      push_cast
      ring
    rw [hlin]
    push_cast
    ring
private lemma sum_aboveCount_eq {r M : ℕ} {x : Fin r → ℕ} (hx : ∀ i, x i ≤ M) :
    (∑ t ∈ Finset.range M, aboveCount r x t) = (shellNorm r x : ℤ) := by
  unfold aboveCount shellNorm
  rw [Finset.sum_comm]
  simp only [Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ sum_indicator_lt_eq (hx i)
private lemma double_sum_abs_eq_levelSet {r1 r2 M : ℕ} {x : Fin r1 → ℕ} {y : Fin r2 → ℕ}
    (hx : ∀ i, x i ≤ M) (hy : ∀ j, y j ≤ M) :
    (∑ i : Fin r1, ∑ j : Fin r2, |(x i : ℤ) - (y j : ℤ)|) = ∑ t ∈ Finset.range M,
      ((r2 : ℤ) * aboveCount r1 x t - 2 * aboveCount r1 x t * aboveCount r2 y t +
        (r1 : ℤ) * aboveCount r2 y t) := by
  simp_rw [fun i j ↦ abs_sub_eq_sum_sq_indicator (hx i) (hy j)]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hexp : ∀ (i : Fin r1) (j : Fin r2),
      ((if t < x i then (1 : ℤ) else 0) - (if t < y j then (1 : ℤ) else 0)) ^ 2 =
        (if t < x i then 1 else 0) - 2 * ((if t < x i then 1 else 0) * (if t < y j then 1 else 0)) +
          (if t < y j then 1 else 0) := fun i j ↦ by
    by_cases h1 : t < x i
    · by_cases h2 : t < y j
      · simp [h1, h2]
      · simp [h1, h2]
    · by_cases h2 : t < y j
      · simp [h1, h2]
      · simp [h1, h2]
  simp_rw [hexp]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (∑ x_1 : Fin r1, (if t < x x_1 then (1 : ℤ) else 0) *
      ∑ x_2 : Fin r2, if t < y x_2 then (1 : ℤ) else 0) = aboveCount r1 x t * aboveCount r2 y t by
    unfold aboveCount
    rw [Finset.sum_mul]]
  unfold aboveCount
  ring
/-- **All-Rank Gan-Ichino Level-Set Master Identity**: `Δ(a, b)` equals
`∑_{t < M} (A_t(a) - B_t(b)) (A_t(a) - B_t(b) + (n - m))` for antitone shells bounded by `M`. -/
theorem excessDecay_eq_levelSet_sum {S W : UnitaryWittRank}
    (hS : 2 * S.wittIndex ≤ S.hermitianDim) (hW : 2 * W.wittIndex ≤ W.hermitianDim)
    {a : Fin S.wittIndex → ℕ} {b : Fin W.wittIndex → ℕ} (ha : Antitone a) (hb : Antitone b)
    {M : ℕ} (haM : ∀ i, a i ≤ M) (hbM : ∀ j, b j ≤ M) :
    excessDecayExponent S W a b = ∑ t ∈ Finset.range M,
      (aboveCount S.wittIndex a t - aboveCount W.wittIndex b t) *
        (aboveCount S.wittIndex a t - aboveCount W.wittIndex b t +
          ((W.hermitianDim : ℤ) - (S.hermitianDim : ℤ))) := by
  suffices h2 : 2 * excessDecayExponent S W a b = 2 * ∑ t ∈ Finset.range M,
      (aboveCount S.wittIndex a t - aboveCount W.wittIndex b t) *
        (aboveCount S.wittIndex a t - aboveCount W.wittIndex b t +
          ((W.hermitianDim : ℤ) - (S.hermitianDim : ℤ))) by omega
  have hmax2 : ∀ u v : ℕ, 2 * (max u v : ℤ) = (u : ℤ) + (v : ℤ) + |(u : ℤ) - (v : ℤ)| := by
    intro u v
    rcases le_total u v with huv | hvu
    · rw [show (max u v : ℤ) = (v : ℤ) by exact_mod_cast max_eq_right huv,
        abs_of_nonpos (by omega)]
      omega
    · rw [show (max u v : ℤ) = (u : ℤ) by exact_mod_cast max_eq_left hvu,
        abs_of_nonneg (by omega)]
      omega
  have hwV_z : (anisotropicDim S : ℤ) = (S.hermitianDim : ℤ) - 2 * (S.wittIndex : ℤ) := by
    have hw := (witt_signature_identities hS).1
    omega
  have hwW_z : (anisotropicDim W : ℤ) = (W.hermitianDim : ℤ) - 2 * (W.wittIndex : ℤ) := by
    have hw := (witt_signature_identities hW).1
    omega
  have hweyl : ∀ (m r : ℕ) (x : Fin r → ℕ), Antitone x →
      2 * weylShellExponent m r x = 2 * ((m : ℤ) - (r : ℤ)) * (shellNorm r x : ℤ) +
        ∑ i : Fin r, ∑ i' : Fin r, |(x i : ℤ) - (x i' : ℤ)| := fun m r x hx ↦ by
    rw [sum_pairs_abs_antitone hx]
    unfold weylShellExponent weylHalfSumCoeff shellNorm
    simp only [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hweil : 2 * weilOscillatorExponent S W a b =
      2 * ((W.hermitianDim : ℤ) - (W.wittIndex : ℤ)) * (shellNorm S.wittIndex a : ℤ) +
        2 * ((S.hermitianDim : ℤ) - (S.wittIndex : ℤ)) * (shellNorm W.wittIndex b : ℤ) +
        2 * ∑ i : Fin S.wittIndex, ∑ j : Fin W.wittIndex, |(a i : ℤ) - (b j : ℤ)| := by
    unfold weilOscillatorExponent
    have hdbl : 2 * ∑ i : Fin S.wittIndex, ∑ j : Fin W.wittIndex, (max (a i) (b j) : ℤ) =
        ∑ i : Fin S.wittIndex, ∑ j : Fin W.wittIndex,
          ((a i : ℤ) + (b j : ℤ) + |(a i : ℤ) - (b j : ℤ)|) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hmax2 (a i) (b j)
    have hsplit : (∑ i : Fin S.wittIndex, ∑ j : Fin W.wittIndex,
        ((a i : ℤ) + (b j : ℤ) + |(a i : ℤ) - (b j : ℤ)|)) =
        (W.wittIndex : ℤ) * (shellNorm S.wittIndex a : ℤ) +
          (S.wittIndex : ℤ) * (shellNorm W.wittIndex b : ℤ) +
          ∑ i : Fin S.wittIndex, ∑ j : Fin W.wittIndex, |(a i : ℤ) - (b j : ℤ)| := by
      unfold shellNorm
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_sum]
      rw [← Finset.mul_sum]
    rw [show ∀ X Y Z : ℤ, 2 * (2 * X + Y + Z) = 2 * (2 * X) + 2 * Y + 2 * Z from
      fun _ _ _ ↦ by ring, hdbl, hsplit, hwV_z, hwW_z]
    ring
  unfold excessDecayExponent
  rw [show ∀ x y z : ℤ, 2 * (x - y - z) = 2 * x - 2 * y - 2 * z from fun _ _ _ ↦ by ring,
    hweil, hweyl _ _ a ha, hweyl _ _ b hb, double_sum_abs_eq_levelSet haM hbM,
    double_sum_abs_eq_levelSet haM haM, double_sum_abs_eq_levelSet hbM hbM,
    ← sum_aboveCount_eq haM, ← sum_aboveCount_eq hbM]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Integer quadratic-linear non-negativity `0 ≤ k (k + e)` for every `k ∈ ℤ` when `e ∈ {0, 1}`. -/
theorem int_mul_add_nonneg_of_nearly_equal {k e : ℤ} (he : e = 0 ∨ e = 1) : 0 ≤ k * (k + e) := by
  rcases he with rfl | rfl
  · rw [add_zero]
    exact mul_self_nonneg k
  · by_cases hk : 0 ≤ k
    · positivity
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
/-- Coercive tail lower bound `Δ(a, b) ≥ ∑_i max(0, a_i - ‖b‖)` across `e ∈ {0, 1}`. -/
theorem excessDecay_ge_tail_sum {T : SeesawThetaPairing} (hT : IsNearlyEqualRankPairing T)
    {a : Fin T.sourceSpace.wittIndex → ℕ} {b : Fin T.targetSpace.wittIndex → ℕ}
    (ha : Antitone a) (hb : Antitone b) :
    (∑ i : Fin T.sourceSpace.wittIndex,
        max (0 : ℤ) ((a i : ℤ) - (shellNorm T.targetSpace.wittIndex b : ℤ))) ≤
      excessDecayExponent T.sourceSpace T.targetSpace a b := by
  rcases T with ⟨S, W, _, _, _, _⟩
  let B := shellNorm W.wittIndex b
  let A := shellNorm S.wittIndex a
  have haM : ∀ i, a i ≤ B + A := fun i ↦ le_add_of_le_right (coord_le_shellNorm a i)
  have hbM : ∀ j, b j ≤ B + A := fun j ↦ le_add_of_le_left (coord_le_shellNorm b j)
  rw [excessDecay_eq_levelSet_sum hT.1.1.1.2.2.2.1 hT.1.1.2.1.2.2.2.1 ha hb haM hbM,
    Finset.sum_range_add]
  have hhead := Finset.sum_nonneg (s := Finset.range B) fun t _ ↦
    int_mul_add_nonneg_of_nearly_equal
      (k := aboveCount S.wittIndex a t - aboveCount W.wittIndex b t) hT.2.2
  unfold pairingRankExcessZ at hhead
  have htail_b : ∀ s : ℕ, aboveCount W.wittIndex b (B + s) = 0 := fun s ↦
    Finset.sum_eq_zero fun j _ ↦ by
      simp [not_lt_of_ge (le_trans (coord_le_shellNorm b j) (Nat.le_add_right B s))]
  have htail_ge : (∑ s ∈ Finset.range A, aboveCount S.wittIndex a (B + s)) ≤
      ∑ s ∈ Finset.range A, (aboveCount S.wittIndex a (B + s) - aboveCount W.wittIndex b (B + s)) *
        (aboveCount S.wittIndex a (B + s) - aboveCount W.wittIndex b (B + s) +
          ((W.hermitianDim : ℤ) - (S.hermitianDim : ℤ))) := by
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [htail_b s, sub_zero]
    have hA : 0 ≤ aboveCount S.wittIndex a (B + s) := Finset.sum_nonneg fun _ _ ↦ by
      split_ifs
      · exact zero_le_one
      · exact le_rfl
    have he0 : 0 ≤ (W.hermitianDim : ℤ) - (S.hermitianDim : ℤ) := by
      have he := hT.2.2
      unfold pairingRankExcessZ at he
      dsimp at he
      omega
    by_cases hA0 : aboveCount S.wittIndex a (B + s) = 0
    · rw [hA0]
      simp
    · nlinarith [show 1 ≤ aboveCount S.wittIndex a (B + s) by omega]
  have htail_eval : (∑ s ∈ Finset.range A, aboveCount S.wittIndex a (B + s)) =
      ∑ i : Fin S.wittIndex, max (0 : ℤ) ((a i : ℤ) - (B : ℤ)) := by
    unfold aboveCount
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hcmp : B ≤ a i
    · simp_rw [show ∀ s : ℕ, (B + s < a i) ↔ (s < a i - B) from fun _ ↦ by omega]
      rw [sum_indicator_lt_eq (le_trans (Nat.sub_le (a i) B) (coord_le_shellNorm a i)),
        Nat.cast_sub hcmp, max_eq_right (by omega)]
    · simp [show ∀ s : ℕ, ¬ (B + s < a i) from fun _ ↦ by omega,
        max_eq_left (show (a i : ℤ) - (B : ℤ) ≤ 0 by omega)]
  linarith
private lemma level_sq_add_margin_ge (cA cB : ℤ) {δ : ℝ} (hδ : 0 < δ)
    (hcA : ∃ n : ℕ, cA = (n : ℤ)) (b_pos : Prop) [Decidable b_pos] (hb1 : b_pos → 1 ≤ cB) :
    (if b_pos then min (1 / 2) (δ / 2) else 0) + (δ / 2) * (cA : ℝ) ≤
      ((cA : ℝ) - (cB : ℝ)) ^ 2 + δ * (cA : ℝ) := by
  rcases hcA with ⟨nA, rfl⟩
  split_ifs with hp
  · rcases Nat.eq_zero_or_pos nA with rfl | hnA
    · have hB : (1 : ℝ) ≤ (cB : ℝ) := by exact_mod_cast hb1 hp
      have hm : min (1 / 2) (δ / 2) ≤ (1 : ℝ) := le_trans (min_le_left _ _) (by norm_num)
      nlinarith [sq_nonneg ((cB : ℝ) - 1)]
    · have hA : (1 : ℝ) ≤ ((nA : ℤ) : ℝ) := by exact_mod_cast hnA
      nlinarith [min_le_right (1 / 2) (δ / 2), sq_nonneg (((nA : ℤ) : ℝ) - (cB : ℝ))]
  · have hA0 : (0 : ℝ) ≤ ((nA : ℤ) : ℝ) := by positivity
    nlinarith [sq_nonneg (((nA : ℤ) : ℝ) - (cB : ℝ))]
/-- Equal-rank discrete-series level inequality: when `e = 0` and `0 < δ`, `Δ(a, b) + δ ‖a‖`
dominates `(min(1/2, δ/2) / r_W) ‖b‖ + (δ / 2) ‖a‖`. -/
theorem excessDecay_add_margin_ge {T : SeesawThetaPairing} (hT : IsEqualRankPairing T)
    {δ : ℝ} (hδ : 0 < δ) {a : Fin T.sourceSpace.wittIndex → ℕ}
    {b : Fin T.targetSpace.wittIndex → ℕ} (ha : Antitone a) (hb : Antitone b) :
    (min (1 / 2) (δ / 2) / (T.targetSpace.wittIndex : ℝ)) *
        (shellNorm T.targetSpace.wittIndex b : ℝ) +
      (δ / 2) * (shellNorm T.sourceSpace.wittIndex a : ℝ) ≤
      (excessDecayExponent T.sourceSpace T.targetSpace a b : ℝ) +
        δ * (shellNorm T.sourceSpace.wittIndex a : ℝ) := by
  rcases T with ⟨S, W, _, _, _, _⟩
  have hrW : 1 ≤ W.wittIndex := hT.1.1.2.1.2.2.1
  let M := shellNorm W.wittIndex b + shellNorm S.wittIndex a
  have haM : ∀ i, a i ≤ M := fun i ↦ le_add_of_le_right (coord_le_shellNorm a i)
  have hbM : ∀ j, b j ≤ M := fun j ↦ le_add_of_le_left (coord_le_shellNorm b j)
  have hId := excessDecay_eq_levelSet_sum hT.1.1.1.2.2.2.1 hT.1.1.2.1.2.2.2.1 ha hb haM hbM
  have he0 : (W.hermitianDim : ℤ) - (S.hermitianDim : ℤ) = 0 := hT.2.2
  rw [he0] at hId
  simp only [add_zero] at hId
  have hA_r : (shellNorm S.wittIndex a : ℝ) =
      ∑ t ∈ Finset.range M, (aboveCount S.wittIndex a t : ℝ) := by
    exact_mod_cast (sum_aboveCount_eq haM).symm
  have hcast : (excessDecayExponent S W a b : ℝ) + δ * (shellNorm S.wittIndex a : ℝ) =
      ∑ t ∈ Finset.range M, (((aboveCount S.wittIndex a t : ℝ) -
        (aboveCount W.wittIndex b t : ℝ)) ^ 2 + δ * (aboveCount S.wittIndex a t : ℝ)) := by
    have hId_r : (excessDecayExponent S W a b : ℝ) = ∑ t ∈ Finset.range M,
        ((aboveCount S.wittIndex a t : ℝ) - (aboveCount W.wittIndex b t : ℝ)) ^ 2 := by
      rw [hId]
      push_cast
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hId_r, hA_r, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [hcast]
  have hsum_le := Finset.sum_le_sum (s := Finset.range M) fun t _ ↦
    level_sq_add_margin_ge (aboveCount S.wittIndex a t) (aboveCount W.wittIndex b t) hδ
      ⟨(Finset.univ.filter fun i ↦ t < a i).card, by
        unfold aboveCount
        rw [← Finset.sum_filter]
        simp⟩ (t < b ⟨0, hrW⟩) (fun htb ↦ by
        unfold aboveCount
        simpa [htb] using Finset.single_le_sum
          (f := fun j : Fin W.wittIndex ↦ if t < b j then (1 : ℤ) else 0)
          (fun _ _ ↦ by
            split_ifs
            · exact zero_le_one
            · exact le_rfl) (Finset.mem_univ (⟨0, hrW⟩ : Fin W.wittIndex)))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← hA_r] at hsum_le
  have hB0_sum : (∑ t ∈ Finset.range M, if t < b ⟨0, hrW⟩ then min (1 / 2) (δ / 2) else (0 : ℝ)) =
      min (1 / 2) (δ / 2) * (b ⟨0, hrW⟩ : ℝ) := by
    have hb0_le : b ⟨0, hrW⟩ ≤ M := le_add_of_le_left (coord_le_shellNorm b ⟨0, hrW⟩)
    have hflt : (Finset.range M).filter (fun t ↦ t < b ⟨0, hrW⟩) = Finset.range (b ⟨0, hrW⟩) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [← Finset.sum_filter, hflt]
    simp [mul_comm]
  rw [hB0_sum] at hsum_le
  have hrW_pos : (0 : ℝ) < (W.wittIndex : ℝ) := by exact_mod_cast hrW
  have hdiv : (min (1 / 2) (δ / 2) / (W.wittIndex : ℝ)) *
      (shellNorm W.wittIndex b : ℝ) ≤ min (1 / 2) (δ / 2) * (b ⟨0, hrW⟩ : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hrW_pos]
    have hnh : (shellNorm W.wittIndex b : ℝ) ≤ (W.wittIndex : ℝ) * (b ⟨0, hrW⟩ : ℝ) := by
      exact_mod_cast shellNorm_le_mul_head hrW hb
    nlinarith [lt_min (show (0 : ℝ) < 1 / 2 by norm_num) (show 0 < δ / 2 by linarith)]
  linarith
/-! ### 4. Gan-Ichino Temperedness Transfer and Equal-Rank L² Preservation -/
/-- Dominant-cone indicator weighting `x` on antitone Cartan shells `a` and `0` outside `A^+`. -/
noncomputable def dominantConeWeight {r : ℕ} (a : Fin r → ℕ) (x : ℝ) : ℝ :=
  @ite ℝ (Antitone a) (Classical.dec (Antitone a)) x 0
/-- Evaluation of `dominantConeWeight` on an antitone Cartan shell `a`. -/
@[scoped simp] theorem dominantConeWeight_of_antitone {r : ℕ} {a : Fin r → ℕ}
    (ha : Antitone a) (x : ℝ) : dominantConeWeight a x = x := by simp [dominantConeWeight, ha]
/-- Vanishing of `dominantConeWeight` outside the antitone dominant cone. -/
theorem dominantConeWeight_of_not_antitone {r : ℕ} {a : Fin r → ℕ}
    (ha : ¬ Antitone a) (x : ℝ) : dominantConeWeight a x = 0 := by simp [dominantConeWeight, ha]
/-- Source matrix-coefficient shell majorant `C (1 + ‖a‖)^N (√q_v)^{-(δ ‖a‖ + ⟨2ρ_V, a⟩)}`. -/
noncomputable def sourceMajorantShell (T : SeesawThetaPairing)
    (a : Fin T.sourceSpace.wittIndex → ℕ) : ℝ :=
  T.sourceBound.leadConst * (1 + (shellNorm T.sourceSpace.wittIndex a : ℝ)) ^
    T.sourceBound.polyDegree * halfResidueScale T.sourceSpace.residueCard ^
      (-(T.sourceBound.decayMargin * (shellNorm T.sourceSpace.wittIndex a : ℝ) +
        (weylShellExponent T.sourceSpace.hermitianDim T.sourceSpace.wittIndex a : ℝ)))
/-- Cartan-shell Rallis/Gan-Ichino doubling integrand on `A_V^+` at target shell `b ∈ A_W^+`. -/
noncomputable def thetaShellIntegrand (T : SeesawThetaPairing)
    (b : Fin T.targetSpace.wittIndex → ℕ) (a : Fin T.sourceSpace.wittIndex → ℕ) : ℝ :=
  dominantConeWeight a (cartanVolumeWeight T.sourceSpace.residueCard T.sourceSpace.hermitianDim
    T.sourceSpace.wittIndex a * weilOscillatorKernel T a b * sourceMajorantShell T a)
/-- Integrated local theta-lift matrix-coefficient majorant `∑'_{a ∈ A_V^+} I_T(b, a)` at `b`. -/
noncomputable def thetaMatrixShellIntegral (T : SeesawThetaPairing)
    (b : Fin T.targetSpace.wittIndex → ℕ) : ℝ :=
  ∑' a : Fin T.sourceSpace.wittIndex → ℕ, thetaShellIntegrand T b a
/-- Harish-Chandra temperedness transfer property on `U(W_v)` across all dominant `b ∈ A_W^+`. -/
def IsTemperedThetaTransfer (T : SeesawThetaPairing) : Prop :=
  IsWellFormedDualPairing T ∧
    (∀ b : Fin T.targetSpace.wittIndex → ℕ, Antitone b → Summable (thetaShellIntegrand T b)) ∧
    ∃ C : ℝ, ∃ N : ℕ, 0 < C ∧ ∀ b : Fin T.targetSpace.wittIndex → ℕ, Antitone b →
      thetaMatrixShellIntegral T b ≤ C * xiShellDecay T.targetSpace.residueCard
        T.targetSpace.hermitianDim T.targetSpace.wittIndex N b
/-- Square-integrability (discrete-series) transfer property on `U(W_v)` modulo center. -/
def IsSquareIntegrableThetaTransfer (T : SeesawThetaPairing) : Prop :=
  IsTemperedThetaTransfer T ∧ ∃ C : ℝ, ∃ η : ℝ, 0 < C ∧ 0 < η ∧
    (∀ b : Fin T.targetSpace.wittIndex → ℕ, Antitone b →
      thetaMatrixShellIntegral T b ≤ C * halfResidueScale T.targetSpace.residueCard ^
        (-(η * (shellNorm T.targetSpace.wittIndex b : ℝ) +
          (weylShellExponent T.targetSpace.hermitianDim T.targetSpace.wittIndex b : ℝ)))) ∧
    Summable (fun b : Fin T.targetSpace.wittIndex → ℕ ↦
      dominantConeWeight b (cartanVolumeWeight T.targetSpace.residueCard
        T.targetSpace.hermitianDim T.targetSpace.wittIndex b * (thetaMatrixShellIntegral T b) ^ 2))
private lemma pow_one_add_shellNorm_le_prod {r : ℕ} (a : Fin r → ℕ) (N : ℕ) :
    (1 + (shellNorm r a : ℝ)) ^ N ≤ ∏ i : Fin r, (1 + (a i : ℝ)) ^ N := by
  have h1 : 1 + (shellNorm r a : ℝ) ≤ ∏ i : Fin r, (1 + (a i : ℝ)) := by
    induction r with
    | zero => simp [shellNorm]
    | succ k ih =>
      unfold shellNorm at ih ⊢
      rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, Nat.cast_add]
      have hprev := ih (fun i ↦ a i.castSucc)
      simp only [Nat.cast_sum] at hprev ⊢
      have hsum_nn : 0 ≤ ∑ i : Fin k, (a i.castSucc : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      nlinarith [Nat.cast_nonneg (α := ℝ) (a (Fin.last k))]
  exact (Finset.prod_pow Finset.univ N (fun i : Fin r ↦ 1 + (a i : ℝ))).symm ▸
    pow_le_pow_left₀ (by positivity) h1 N
private lemma summable_poly_geom {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (N : ℕ) :
    Summable (fun u : ℕ ↦ (1 + (u : ℝ)) ^ N * ρ ^ u) := by
  have hnorm : ‖ρ‖ < 1 := by
    rw [Real.norm_of_nonneg (le_of_lt hρ0)]
    exact hρ1
  have h0 : Summable (fun n : ℕ ↦ (n : ℝ) ^ N * ρ ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one N hnorm
  have hshift : Summable (fun u : ℕ ↦ ((u + 1 : ℕ) : ℝ) ^ N * ρ ^ (u + 1)) :=
    (summable_nat_add_iff 1).mpr h0
  refine (hshift.mul_left ρ⁻¹).congr fun u ↦ ?_
  calc
    ρ⁻¹ * (((u + 1 : ℕ) : ℝ) ^ N * ρ ^ (u + 1)) = (ρ⁻¹ * ρ) * ((1 + (u : ℝ)) ^ N * ρ ^ u) := by
      push_cast
      rw [pow_succ']
      ring
    _ = (1 + (u : ℝ)) ^ N * ρ ^ u := by rw [inv_mul_cancel₀ (ne_of_gt hρ0), one_mul]
private lemma summable_cutoff_poly_geom {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (N B : ℕ) :
    Summable (fun u : ℕ ↦ (1 + (u : ℝ)) ^ N * ρ ^ (max (0 : ℝ) ((u : ℝ) - (B : ℝ)))) ∧
      (∑' u : ℕ, (1 + (u : ℝ)) ^ N * ρ ^ (max (0 : ℝ) ((u : ℝ) - (B : ℝ)))) ≤
        (1 + ∑' k : ℕ, (1 + (k : ℝ)) ^ N * ρ ^ k) * (1 + (B : ℝ)) ^ (N + 1) := by
  let g : ℕ → ℝ := fun u ↦ (1 + (u : ℝ)) ^ N * ρ ^ (max (0 : ℝ) ((u : ℝ) - (B : ℝ)))
  have hpg := summable_poly_geom hρ0 hρ1 N
  have htail_le : ∀ k : ℕ, g (k + B) ≤ (1 + (B : ℝ)) ^ N * ((1 + (k : ℝ)) ^ N * ρ ^ k) := fun k ↦ by
    dsimp [g]
    rw [show max (0 : ℝ) (((k + B : ℕ) : ℝ) - (B : ℝ)) = (k : ℝ) by
      push_cast
      rw [add_sub_cancel_right]
      exact max_eq_right (Nat.cast_nonneg k), Real.rpow_natCast]
    have hpow := pow_le_pow_left₀ (by positivity) (show 1 + ((k + B : ℕ) : ℝ) ≤
      (1 + (B : ℝ)) * (1 + (k : ℝ)) by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) B]) N
    rw [mul_pow] at hpow
    nlinarith [pow_pos hρ0 k]
  have htail_sum : Summable (fun k : ℕ ↦ g (k + B)) := Summable.of_nonneg_of_le
    (fun _ ↦ by
      dsimp [g]
      positivity) htail_le (hpg.mul_left ((1 + (B : ℝ)) ^ N))
  have hfull : Summable g := (summable_nat_add_iff B).mp htail_sum
  refine ⟨hfull, ?_⟩
  change (∑' u : ℕ, g u) ≤ _
  rw [← hfull.sum_add_tsum_nat_add B]
  have hhead : (∑ u ∈ Finset.range B, g u) ≤ (B : ℝ) * (1 + (B : ℝ)) ^ N := by
    refine le_trans (Finset.sum_le_sum (f := g) (g := fun _ ↦ (1 + (B : ℝ)) ^ N) fun u hu ↦ ?_)
      (by simp)
    dsimp [g]
    have huB : (u : ℝ) ≤ (B : ℝ) := by exact_mod_cast le_of_lt (Finset.mem_range.mp hu)
    rw [max_eq_left (by linarith), Real.rpow_zero, mul_one]
    exact pow_le_pow_left₀ (by positivity) (by linarith) N
  have htail_bd := le_trans (htail_sum.tsum_le_tsum htail_le (hpg.mul_left ((1 + (B : ℝ)) ^ N)))
    (le_of_eq tsum_mul_left)
  have hpg_nn : 0 ≤ ∑' k : ℕ, (1 + (k : ℝ)) ^ N * ρ ^ k := tsum_nonneg fun _ ↦ by positivity
  have h1B : (1 : ℝ) ≤ 1 + (B : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg B)
  have hB1 : (1 + (B : ℝ)) ^ N ≤ (1 + (B : ℝ)) ^ (N + 1) := pow_le_pow_right₀ h1B (Nat.le_succ N)
  have hB_pow : (B : ℝ) * (1 + (B : ℝ)) ^ N ≤ (1 + (B : ℝ)) ^ (N + 1) := by
    rw [pow_succ']
    nlinarith [pow_nonneg (le_trans zero_le_one h1B) N]
  nlinarith
private lemma summable_pi_fin_prod {r : ℕ} {f : ℕ → ℝ} (hf_nn : ∀ u, 0 ≤ f u) (hf : Summable f) :
    Summable (fun a : Fin r → ℕ ↦ ∏ i : Fin r, f (a i)) ∧
      (∑' a : Fin r → ℕ, ∏ i : Fin r, f (a i)) = (∑' u : ℕ, f u) ^ r := by
  induction r with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    rw [tsum_fintype]
    simp
  | succ k ih =>
    have hprod_nn : ∀ a' : Fin k → ℕ, 0 ≤ ∏ i : Fin k, f (a' i) :=
      fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hf_nn _
    let e : (ℕ × (Fin k → ℕ)) ≃ (Fin (k + 1) → ℕ) := Fin.consEquiv (fun _ : Fin (k + 1) ↦ ℕ)
    have hcomp : (fun p : ℕ × (Fin k → ℕ) ↦ ∏ i : Fin (k + 1), f (e p i)) =
        fun p ↦ f p.1 * ∏ i : Fin k, f (p.2 i) :=
      funext fun p ↦ Fin.prod_univ_succ (fun i ↦ f (Fin.cons (α := fun _ ↦ ℕ) p.1 p.2 i))
    have hsum_succ : Summable (fun a : Fin (k + 1) → ℕ ↦ ∏ i : Fin (k + 1), f (a i)) := by
      rw [← e.summable_iff]
      change Summable (fun p : ℕ × (Fin k → ℕ) ↦ ∏ i : Fin (k + 1), f (e p i))
      rw [hcomp]
      exact Summable.mul_of_nonneg hf ih.1 hf_nn hprod_nn
    refine ⟨hsum_succ, ?_⟩
    rw [← e.tsum_eq]
    change (∑' p : ℕ × (Fin k → ℕ), ∏ i : Fin (k + 1), f (e p i)) = _
    rw [hcomp, ← tsum_mul_tsum_of_summable_norm
      (hf.congr fun u ↦ (Real.norm_of_nonneg (hf_nn u)).symm)
      (ih.1.congr fun a' ↦ (Real.norm_of_nonneg (hprod_nn a')).symm), ih.2, pow_succ']
private lemma weilOscillatorPrefactor_pos {T : SeesawThetaPairing}
    (hq : 1 < T.sourceSpace.residueCard) (hsc : 0 < T.schwartzScale) :
    0 < weilOscillatorPrefactor T := by
  unfold weilOscillatorPrefactor
  have hqp : (0 : ℝ) < (T.sourceSpace.residueCard : ℝ) := by exact_mod_cast lt_trans zero_lt_one hq
  positivity
private lemma thetaShellIntegrand_nonneg {T : SeesawThetaPairing}
    (hq : 1 < T.sourceSpace.residueCard) (hsc : 0 < T.schwartzScale)
    (hlead : 0 < T.sourceBound.leadConst) (b : Fin T.targetSpace.wittIndex → ℕ)
    (a : Fin T.sourceSpace.wittIndex → ℕ) : 0 ≤ thetaShellIntegrand T b a := by
  by_cases ha : Antitone a
  · unfold thetaShellIntegrand
    rw [dominantConeWeight_of_antitone ha]
    have hp := halfResidueScale_pos hq
    unfold cartanVolumeWeight weilOscillatorKernel sourceMajorantShell
    exact mul_nonneg (mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hp _))
      (mul_nonneg (le_of_lt (weilOscillatorPrefactor_pos hq hsc))
        (le_of_lt (Real.rpow_pos_of_pos hp _))))
      (mul_nonneg (mul_nonneg (le_of_lt hlead) (by positivity))
        (le_of_lt (Real.rpow_pos_of_pos hp _)))
  · unfold thetaShellIntegrand
    rw [dominantConeWeight_of_not_antitone ha]
private lemma thetaShellIntegrand_eq_dominant (T : SeesawThetaPairing)
    (hq : 1 < T.sourceSpace.residueCard) {a : Fin T.sourceSpace.wittIndex → ℕ} (ha : Antitone a)
    (b : Fin T.targetSpace.wittIndex → ℕ) :
    thetaShellIntegrand T b a = (weilOscillatorPrefactor T * T.sourceBound.leadConst *
        halfResidueScale T.sourceSpace.residueCard ^
          (-(weylShellExponent T.targetSpace.hermitianDim T.targetSpace.wittIndex b : ℝ))) *
      ((1 + (shellNorm T.sourceSpace.wittIndex a : ℝ)) ^ T.sourceBound.polyDegree *
        halfResidueScale T.sourceSpace.residueCard ^
          (-((excessDecayExponent T.sourceSpace T.targetSpace a b : ℝ) +
            T.sourceBound.decayMargin * (shellNorm T.sourceSpace.wittIndex a : ℝ)))) := by
  unfold thetaShellIntegrand
  rw [dominantConeWeight_of_antitone ha]
  unfold cartanVolumeWeight weilOscillatorKernel sourceMajorantShell
  have hp := halfResidueScale_pos hq
  have hmul3 : ∀ (B P C A x y z w u : ℝ), B > 0 → x + y + z = w + u →
      (B ^ x * (P * B ^ y) * (C * A * B ^ z)) = (P * C * B ^ w) * (A * B ^ u) := by
    intro B P C A x y z w u hB hsum
    have h1 : B ^ x * B ^ y * B ^ z = B ^ w * B ^ u := by
      rw [← Real.rpow_add hB, ← Real.rpow_add hB, hsum, Real.rpow_add hB]
    calc
      B ^ x * (P * B ^ y) * (C * A * B ^ z) = P * C * A * (B ^ x * B ^ y * B ^ z) := by ring
      _ = (P * C * B ^ w) * (A * B ^ u) := by
        rw [h1]
        ring
  refine hmul3 _ _ _ _ _ _ _ _ _ hp ?_
  unfold excessDecayExponent
  push_cast
  ring
private lemma thetaMatrixShellIntegral_le_prod {T : SeesawThetaPairing}
    (hq : 1 < T.sourceSpace.residueCard) (hsc : 0 < T.schwartzScale)
    (hlead : 0 < T.sourceBound.leadConst) {b : Fin T.targetSpace.wittIndex → ℕ}
    {c : ℝ} {f : ℕ → ℝ} (hc : 0 ≤ c) (hf_nn : ∀ u, 0 ≤ f u) (hf : Summable f)
    (hmaj_dom : ∀ a : Fin T.sourceSpace.wittIndex → ℕ, Antitone a →
      thetaShellIntegrand T b a ≤ c * ∏ i : Fin T.sourceSpace.wittIndex, f (a i)) :
    Summable (thetaShellIntegrand T b) ∧
      thetaMatrixShellIntegral T b ≤ c * (∑' u : ℕ, f u) ^ T.sourceSpace.wittIndex := by
  have hpi := summable_pi_fin_prod (r := T.sourceSpace.wittIndex) hf_nn hf
  have hmaj : ∀ a : Fin T.sourceSpace.wittIndex → ℕ,
      thetaShellIntegrand T b a ≤ c * ∏ i : Fin T.sourceSpace.wittIndex, f (a i) := fun a ↦ by
    by_cases ha : Antitone a
    · exact hmaj_dom a ha
    · unfold thetaShellIntegrand
      rw [dominantConeWeight_of_not_antitone ha]
      exact mul_nonneg hc (Finset.prod_nonneg fun _ _ ↦ hf_nn _)
  have hg_sum := hpi.1.mul_left c
  have hsum := Summable.of_nonneg_of_le (thetaShellIntegrand_nonneg hq hsc hlead b) hmaj hg_sum
  refine ⟨hsum, ?_⟩
  unfold thetaMatrixShellIntegral
  have hle := Summable.tsum_le_tsum hmaj hsum hg_sum
  have hmul : (∑' a : Fin T.sourceSpace.wittIndex → ℕ,
      c * ∏ i : Fin T.sourceSpace.wittIndex, f (a i)) =
      c * ∑' a : Fin T.sourceSpace.wittIndex → ℕ, ∏ i : Fin T.sourceSpace.wittIndex, f (a i) :=
    tsum_mul_left
  rw [hmul, hpi.2] at hle
  exact hle
/-- **Gan-Ichino Temperedness Transfer Theorem** (Gan-Ichino 2014, Proposition 5.5): in the
nearly-equal-rank regime `dim_E W_v = m + e` with `e ∈ {0, 1}` and `m ≥ 2`, Harish-Chandra
temperedness of `π_v` on `U(V_v)` transfers to `U(W_v)`. -/
theorem tempered_theta_transfer {T : SeesawThetaPairing} (hPair : IsNearlyEqualRankPairing T)
    (hTemp : IsTemperedMatrixBound T.sourceSpace T.sourceBound) : IsTemperedThetaTransfer T := by
  let S := T.sourceSpace
  let W := T.targetSpace
  let B := T.sourceBound
  have hqS : 1 < S.residueCard := hPair.1.1.1.1
  have hsc : 0 < T.schwartzScale := hPair.1.2.1
  have hlead : 0 < B.leadConst := hTemp.1
  have hbase_gt := one_lt_halfResidueScale hqS
  have hbase_pos := halfResidueScale_pos hqS
  have hpref_pos := weilOscillatorPrefactor_pos hqS hsc
  let K1 : ℝ := 1 + ∑' k : ℕ, (1 + (k : ℝ)) ^ B.polyDegree * (halfResidueScale S.residueCard)⁻¹ ^ k
  have hK1_pos : 0 < K1 := by
    unfold K1
    have hnn : 0 ≤ ∑' k : ℕ, (1 + (k : ℝ)) ^ B.polyDegree *
        (halfResidueScale S.residueCard)⁻¹ ^ k := tsum_nonneg fun _ ↦ by positivity
    linarith
  have hpt : ∀ (b : Fin W.wittIndex → ℕ), Antitone b → Summable (thetaShellIntegrand T b) ∧
      thetaMatrixShellIntegral T b ≤ (weilOscillatorPrefactor T * B.leadConst * K1 ^ S.wittIndex) *
        xiShellDecay W.residueCard W.hermitianDim W.wittIndex ((B.polyDegree + 1) * S.wittIndex)
          b := by
    intro b hb
    have hcut := summable_cutoff_poly_geom (inv_pos.mpr hbase_pos) (inv_lt_one_of_one_lt₀ hbase_gt)
      B.polyDegree (shellNorm W.wittIndex b)
    let cPref : ℝ := weilOscillatorPrefactor T * B.leadConst *
      halfResidueScale S.residueCard ^ (-(weylShellExponent W.hermitianDim W.wittIndex b : ℝ))
    have hc_nn : 0 ≤ cPref := mul_nonneg (mul_nonneg (le_of_lt hpref_pos) (le_of_lt hlead))
      (le_of_lt (Real.rpow_pos_of_pos hbase_pos _))
    have hbd := thetaMatrixShellIntegral_le_prod hqS hsc hlead hc_nn (fun _ ↦ by positivity)
      hcut.1 (fun a ha ↦ by
        rw [thetaShellIntegrand_eq_dominant T hqS ha b]
        have hex_le : (∑ i : Fin S.wittIndex,
            max (0 : ℝ) ((a i : ℝ) - (shellNorm W.wittIndex b : ℝ))) ≤
            (excessDecayExponent S W a b : ℝ) := by
          exact_mod_cast excessDecay_ge_tail_sum hPair ha hb
        have hm_nn := mul_nonneg hTemp.2.1 (Nat.cast_nonneg (shellNorm S.wittIndex a))
        have hrpow_le : halfResidueScale S.residueCard ^
            (-((excessDecayExponent S W a b : ℝ) + B.decayMargin * (shellNorm S.wittIndex a : ℝ))) ≤
            ∏ i : Fin S.wittIndex, (halfResidueScale S.residueCard)⁻¹ ^
              (max (0 : ℝ) ((a i : ℝ) - (shellNorm W.wittIndex b : ℝ))) := by
          refine le_trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt hbase_gt)
            (show _ ≤ -(∑ i : Fin S.wittIndex,
              max (0 : ℝ) ((a i : ℝ) - (shellNorm W.wittIndex b : ℝ))) by linarith)) ?_
          rw [← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hbase_pos]
          refine le_of_eq (Finset.prod_congr rfl fun _ _ ↦ ?_)
          rw [Real.rpow_neg (le_of_lt hbase_pos), Real.inv_rpow (le_of_lt hbase_pos)]
        have hprod := mul_le_mul (pow_one_add_shellNorm_le_prod a B.polyDegree)
          hrpow_le (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
        rw [← Finset.prod_mul_distrib] at hprod
        exact mul_le_mul_of_nonneg_left hprod hc_nn)
    refine ⟨hbd.1, ?_⟩
    unfold xiShellDecay
    rw [hPair.1.1.2.2.1]
    refine le_trans hbd.2 (le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (tsum_nonneg fun _ ↦ by positivity) hcut.2 _) hc_nn) (le_of_eq ?_))
    unfold cPref
    rw [mul_pow, ← pow_mul]
    ring
  exact ⟨hPair.1, fun b hb ↦ (hpt b hb).1,
    weilOscillatorPrefactor T * B.leadConst * K1 ^ S.wittIndex,
    (B.polyDegree + 1) * S.wittIndex, by positivity, fun b hb ↦ (hpt b hb).2⟩
/-- **Gan-Ichino Equal-Rank Square-Integrability Transfer Theorem** (Gan-Ichino 2014,
Proposition 5.5): at equal rank `e = 0` (`m ≥ 2`), discrete-series decay (`δ > 0`) transfers to
strict exponential `L²` decay (`η > 0`) and global Cartan-shell `L²` summability on `U(W_v)`. -/
theorem square_integrable_theta_transfer {T : SeesawThetaPairing} (hPair : IsEqualRankPairing T)
    (hDS : IsDiscreteSeriesBound T.sourceSpace T.sourceBound) :
    IsSquareIntegrableThetaTransfer T := by
  have hTempOut := tempered_theta_transfer (isNearlyEqualPairing_of_equal hPair) hDS.1
  let S := T.sourceSpace
  let W := T.targetSpace
  let B := T.sourceBound
  have hqS : 1 < S.residueCard := hPair.1.1.1.1
  have hsc : 0 < T.schwartzScale := hPair.1.2.1
  have hlead : 0 < B.leadConst := hDS.1.1
  have hbase_gt := one_lt_halfResidueScale hqS
  have hbase_pos := halfResidueScale_pos hqS
  have hpref_pos := weilOscillatorPrefactor_pos hqS hsc
  let η : ℝ := min (1 / 2) (B.decayMargin / 2) / (W.wittIndex : ℝ)
  have hη : 0 < η := div_pos (lt_min (by norm_num) (by linarith [hDS.2]))
    (by exact_mod_cast hPair.1.1.2.1.2.2.1)
  let ρA : ℝ := halfResidueScale S.residueCard ^ (-(B.decayMargin / 2))
  have hpgA := summable_poly_geom (Real.rpow_pos_of_pos hbase_pos _)
    (Real.rpow_lt_one_of_one_lt_of_neg hbase_gt
      (show -(B.decayMargin / 2) < 0 by linarith [hDS.2])) B.polyDegree
  let fA : ℕ → ℝ := fun u ↦ (1 + (u : ℝ)) ^ B.polyDegree * ρA ^ u
  let C_out : ℝ := weilOscillatorPrefactor T * B.leadConst * (1 + (∑' u : ℕ, fA u) ^ S.wittIndex)
  have hCA_pos : 0 < C_out := by
    unfold C_out
    have hnn : 0 ≤ (∑' u : ℕ, fA u) ^ S.wittIndex :=
      pow_nonneg (tsum_nonneg fun _ ↦ by positivity) _
    positivity
  have hexp_bd : ∀ b : Fin W.wittIndex → ℕ, Antitone b → thetaMatrixShellIntegral T b ≤
      C_out * halfResidueScale W.residueCard ^ (-(η * (shellNorm W.wittIndex b : ℝ) +
        (weylShellExponent W.hermitianDim W.wittIndex b : ℝ))) := by
    intro b hb
    let cB : ℝ := weilOscillatorPrefactor T * B.leadConst * halfResidueScale S.residueCard ^
      (-(η * (shellNorm W.wittIndex b : ℝ) + (weylShellExponent W.hermitianDim W.wittIndex b : ℝ)))
    have hcB_nn : 0 ≤ cB := mul_nonneg (mul_nonneg (le_of_lt hpref_pos) (le_of_lt hlead))
      (le_of_lt (Real.rpow_pos_of_pos hbase_pos _))
    have hbd := thetaMatrixShellIntegral_le_prod (f := fA) hqS hsc hlead hcB_nn
      (fun _ ↦ by positivity) hpgA (fun a ha ↦ by
        rw [thetaShellIntegrand_eq_dominant T hqS ha b]
        have hlev := excessDecay_add_margin_ge hPair hDS.2 ha hb
        have hrpow_le : halfResidueScale S.residueCard ^
            (-((excessDecayExponent S W a b : ℝ) + B.decayMargin * (shellNorm S.wittIndex a : ℝ))) ≤
            halfResidueScale S.residueCard ^ (-(η * (shellNorm W.wittIndex b : ℝ))) *
              ∏ i : Fin S.wittIndex, ρA ^ (a i) := by
          refine le_trans (Real.rpow_le_rpow_of_exponent_le (le_of_lt hbase_gt)
            (show _ ≤ -(η * (shellNorm W.wittIndex b : ℝ) +
              (B.decayMargin / 2) * (shellNorm S.wittIndex a : ℝ)) by linarith)) ?_
          rw [neg_add, Real.rpow_add hbase_pos]
          refine le_of_eq (congrArg _ ?_)
          unfold shellNorm
          rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_neg_distrib,
            Real.rpow_sum_of_pos hbase_pos]
          refine Finset.prod_congr rfl fun _ _ ↦ ?_
          unfold ρA
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hbase_pos)]
          exact congrArg _ (by ring)
        have hprod := mul_le_mul (pow_one_add_shellNorm_le_prod a B.polyDegree) hrpow_le
          (le_of_lt (Real.rpow_pos_of_pos hbase_pos _)) (Finset.prod_nonneg fun _ _ ↦ by positivity)
        refine le_trans (mul_le_mul_of_nonneg_left hprod
          (mul_nonneg (mul_nonneg (le_of_lt hpref_pos) (le_of_lt hlead))
            (le_of_lt (Real.rpow_pos_of_pos hbase_pos _)))) (le_of_eq ?_)
        dsimp only [fA]
        rw [Finset.prod_mul_distrib]
        unfold cB
        rw [neg_add, Real.rpow_add hbase_pos]
        ring)
    rw [hPair.1.1.2.2.1]
    refine le_trans hbd.2 ?_
    unfold cB C_out
    nlinarith [mul_pos hpref_pos hlead, Real.rpow_pos_of_pos hbase_pos
      (-(η * (shellNorm W.wittIndex b : ℝ) + (weylShellExponent W.hermitianDim W.wittIndex b : ℝ)))]
  have hbaseW_pos := halfResidueScale_pos hPair.1.1.2.1.1
  let ρB : ℝ := halfResidueScale W.residueCard ^ (-(2 * η))
  let fB : ℕ → ℝ := fun v ↦ (1 + (v : ℝ)) ^ 0 * ρB ^ v
  have hpiB := summable_pi_fin_prod (r := W.wittIndex) (f := fB) (fun _ ↦ by positivity)
    (summable_poly_geom (Real.rpow_pos_of_pos hbaseW_pos _)
      (Real.rpow_lt_one_of_one_lt_of_neg (one_lt_halfResidueScale hPair.1.1.2.1.1)
        (show -(2 * η) < 0 by linarith)) 0)
  refine ⟨hTempOut, C_out, η, hCA_pos, hη, hexp_bd,
    Summable.of_nonneg_of_le (fun b ↦ ?_) (fun b ↦ ?_) (hpiB.1.mul_left (C_out ^ 2))⟩
  · by_cases hb : Antitone b
    · rw [dominantConeWeight_of_antitone hb]
      exact mul_nonneg (le_of_lt (Real.rpow_pos_of_pos hbaseW_pos _)) (sq_nonneg _)
    · rw [dominantConeWeight_of_not_antitone hb]
  · by_cases hb : Antitone b
    · rw [dominantConeWeight_of_antitone hb]
      refine le_trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (tsum_nonneg (thetaShellIntegrand_nonneg hqS hsc hlead b))
          (hexp_bd b hb) 2) (le_of_lt (Real.rpow_pos_of_pos hbaseW_pos _))) (le_of_eq ?_)
      unfold cartanVolumeWeight
      rw [mul_pow, ← Real.rpow_natCast (halfResidueScale _ ^ _) 2,
        ← Real.rpow_mul (le_of_lt hbaseW_pos), mul_left_comm _ (C_out ^ 2),
        ← Real.rpow_add hbaseW_pos]
      congr 1
      have hexp_c : ((2 * weylShellExponent W.hermitianDim W.wittIndex b : ℤ) : ℝ) +
          -(η * (shellNorm W.wittIndex b : ℝ) +
            (weylShellExponent W.hermitianDim W.wittIndex b : ℝ)) * ((2 : ℕ) : ℝ) =
          ∑ j : Fin W.wittIndex, (-(2 * η)) * (b j : ℝ) := by
        unfold shellNorm
        push_cast
        rw [show ∀ s w : ℝ, (2 : ℝ) * w + -(η * s + w) * 2 = -(2 * η) * s from
          fun _ _ ↦ by ring, Finset.mul_sum]
      rw [hexp_c, Real.rpow_sum_of_pos hbaseW_pos]
      refine Finset.prod_congr rfl fun _ _ ↦ ?_
      unfold fB ρB
      simp only [pow_zero, one_mul]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hbaseW_pos)]
    · rw [dominantConeWeight_of_not_antitone hb]
      exact mul_nonneg (sq_nonneg C_out) (Finset.prod_nonneg fun _ _ ↦ by positivity)
/-- Contragredient character-twist invariance (`ψ_v ↔ ψ_v⁻¹`) for local theta transfer. -/
theorem contragredient_transfer_iff (T : SeesawThetaPairing) :
    (IsTemperedThetaTransfer (contragredientPairing T) ↔ IsTemperedThetaTransfer T) ∧
      (IsSquareIntegrableThetaTransfer (contragredientPairing T) ↔
        IsSquareIntegrableThetaTransfer T) := by
  have ht : ∀ U : SeesawThetaPairing,
      IsTemperedThetaTransfer U → IsTemperedThetaTransfer (contragredientPairing U) :=
    fun _ ⟨⟨h1, h2, h3⟩, hs, hb⟩ ↦ ⟨⟨h1, h2, neg_ne_zero.mpr h3⟩, hs, hb⟩
  have hiff : IsTemperedThetaTransfer (contragredientPairing T) ↔ IsTemperedThetaTransfer T :=
    ⟨fun h ↦ contragredientPairing_involutive T ▸ ht _ h, ht T⟩
  exact ⟨hiff, ⟨fun ⟨h1, h2⟩ ↦ ⟨hiff.mp h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hiff.mpr h1, h2⟩⟩⟩
/-- **Equal-Rank Seesaw and Contragredient Symmetry Theorem**: if `T` is an equal-rank pairing
with discrete-series bounds on both `T.sourceSpace` and `flipGramSign T.targetSpace`, then
`seesawSwapPairing T` and `contragredientPairing T` satisfy `IsSquareIntegrableThetaTransfer`. -/
theorem equal_rank_seesaw_symmetry {T : SeesawThetaPairing} (hPair : IsEqualRankPairing T)
    (hDS_src : IsDiscreteSeriesBound T.sourceSpace T.sourceBound)
    (hDS_tgt : IsDiscreteSeriesBound (flipGramSign T.targetSpace) T.sourceBound) :
    IsSquareIntegrableThetaTransfer T ∧ IsSquareIntegrableThetaTransfer (seesawSwapPairing T) ∧
      IsSquareIntegrableThetaTransfer (contragredientPairing T) ∧
      seesawSwapPairing (seesawSwapPairing T) = T :=
  ⟨square_integrable_theta_transfer hPair hDS_src,
    square_integrable_theta_transfer (isEqualRankPairing_seesawSwap hPair) hDS_tgt,
    (contragredient_transfer_iff T).2.mpr (square_integrable_theta_transfer hPair hDS_src),
    seesawSwapPairing_involutive T⟩
/-! ### 5. Higher-Rank Ground Instantiations and Rallis-Tail / Non-Tempered Sharpness -/
/-- Ground equal-rank `m = 2` (`U(1, 1) × U(1, 1)`, `q_v = 3`) theta-lift pairing. -/
noncomputable def equalRankTwoTheta : SeesawThetaPairing :=
  ⟨hermitianU11, skewHermitianU11, discreteRankTwoBound, 3, 1, -2⟩
/-- Ground nearly-equal-rank `m = 3, e = 1` (`U(2, 1) × U(3, 1)`, `q_v = 5`) theta-lift pairing. -/
noncomputable def nearRankThreeTheta : SeesawThetaPairing :=
  ⟨hermitianU21, skewHermitianU31, discreteRankThreeBound, 7, 2, -3⟩
/-- Ground equal-rank `m = 4, e = 0` (`U(2, 2) × U(2, 2)`, `q_v = 7`) theta-lift pairing. -/
noncomputable def equalRankFourTheta : SeesawThetaPairing :=
  ⟨hermitianU22, skewHermitianU22, discreteRankFourBound, 11, 3, -4⟩
/-- Ground Rallis-tower tail `m = 2, n = 4, e = 2` (`U(1, 1) × U(2, 2)`, `q_v = 3`) pairing. -/
noncomputable def rallisTailTwoTheta : SeesawThetaPairing :=
  ⟨hermitianU11, skewHermitianRallisU22, discreteRankTwoBound, 6, 4, -5⟩
/-- Ground non-tempered Langlands source `δ = -2 < 0` (`m = 2, e = 0, q_v = 3`) pairing. -/
noncomputable def nontemperedSourceTheta : SeesawThetaPairing :=
  ⟨hermitianU11, skewHermitianU11, nontemperedLanglandsBound, 9, 5, -7⟩
/-- Ground mismatched-sign pairing (`ε_V ε_W > 0`) refuting `IsWellFormedDualPairing`. -/
noncomputable def mismatchedSignTheta : SeesawThetaPairing :=
  ⟨hermitianU22, hermitianU21, discreteRankThreeBound, 8, 6, -9⟩
/-- Ground verification of dual-pair regimes at `m = 2, 3, 4`. -/
theorem ground_dualPairing_regimes :
    AreDualWittSpaces hermitianU11 skewHermitianU11 ∧ IsEqualRankPairing equalRankTwoTheta ∧
      IsNearlyEqualRankPairing nearRankThreeTheta ∧ IsEqualRankPairing equalRankFourTheta := by
  have hd2 : AreDualWittSpaces hermitianU11 skewHermitianU11 :=
    ⟨ground_quasiSplit_low_ranks.1.1, ground_quasiSplit_low_ranks.2.1.1, rfl, by decide⟩
  exact ⟨hd2, ⟨⟨hd2, by norm_num [equalRankTwoTheta], by decide⟩, by decide, by decide⟩,
    ⟨⟨⟨ground_quasiSplit_low_ranks.2.2.1, ground_nonQuasiSplit_wittRank.1, rfl, by decide⟩,
      by norm_num [nearRankThreeTheta], by decide⟩, by decide, Or.inr (by decide)⟩,
    ⟨⟨⟨ground_quasiSplit_rank_four.1.1, ground_quasiSplit_rank_four.2.1.1, rfl, by decide⟩,
      by norm_num [equalRankFourTheta], by decide⟩, by decide, by decide⟩⟩
/-- Ground verification of `IsWellFormedDualPairing rallisTailTwoTheta` and regime refutations. -/
theorem not_regime_near_and_rallis : IsWellFormedDualPairing rallisTailTwoTheta ∧
      ¬ IsEqualRankPairing nearRankThreeTheta ∧ ¬ IsNearlyEqualRankPairing rallisTailTwoTheta :=
  ⟨⟨⟨ground_quasiSplit_low_ranks.1.1, ground_quasiSplit_rank_four.2.2.1, rfl, by decide⟩,
    by norm_num [rallisTailTwoTheta], by decide⟩, fun h ↦ absurd h.2.2 (by decide),
    fun h ↦ h.2.2.elim (fun h0 ↦ absurd h0 (by decide)) (fun h1 ↦ absurd h1 (by decide))⟩
/-- Ground refutation of dual-pair predicates on `mismatchedSignTheta`. -/
theorem not_wellFormed_mismatchedSignTheta :
    ¬ AreDualWittSpaces mismatchedSignTheta.sourceSpace mismatchedSignTheta.targetSpace ∧
      ¬ IsWellFormedDualPairing mismatchedSignTheta ∧
      ¬ IsNearlyEqualRankPairing mismatchedSignTheta :=
  ⟨fun h ↦ absurd h.2.2.1 (by decide), fun h ↦ absurd h.1.2.2.1 (by decide),
    fun h ↦ absurd h.1.1.2.2.1 (by decide)⟩
/-- Ground higher-rank theta-transfer instantiations at `m = 2, 3, 4` (`q_v = 3, 5, 7`). -/
theorem ground_higher_rank_transfers : IsSquareIntegrableThetaTransfer equalRankTwoTheta ∧
      IsTemperedThetaTransfer nearRankThreeTheta ∧
      IsSquareIntegrableThetaTransfer equalRankFourTheta ∧
      IsSquareIntegrableThetaTransfer (seesawSwapPairing equalRankTwoTheta) ∧
      IsSquareIntegrableThetaTransfer (seesawSwapPairing equalRankFourTheta) := by
  have hsym2 := equal_rank_seesaw_symmetry ground_dualPairing_regimes.2.1
    ground_discreteSeries_bounds.2.1 ground_discreteSeries_bounds.2.1
  have hsym4 := equal_rank_seesaw_symmetry ground_dualPairing_regimes.2.2.2
    ground_discreteSeries_bounds.2.2.2 ground_discreteSeries_bounds.2.2.2
  exact ⟨hsym2.1, tempered_theta_transfer ground_dualPairing_regimes.2.2.1
      ground_discreteSeries_bounds.2.2.1.1, hsym4.1, hsym2.2.1, hsym4.2.1⟩
private def dominantRay (r k : ℕ) : Fin r → ℕ := fun j ↦ if j.1 = 0 then k else 0
private lemma dominantRay_props {m r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    Antitone (dominantRay r k) ∧ (∀ i, dominantRay r k i ≤ k) ∧ shellNorm r (dominantRay r k) = k ∧
      weylShellExponent m r (dominantRay r k) = ((m : ℤ) - 1) * (k : ℤ) ∧
      ∀ t < k, aboveCount r (dominantRay r k) t = 1 := by
  refine ⟨fun _ _ hj ↦ ?_, fun _ ↦ ?_, ?_, ?_, fun t htk ↦ ?_⟩
  · unfold dominantRay
    split_ifs
    · exact le_rfl
    · omega
    · exact Nat.zero_le k
    · exact le_rfl
  · unfold dominantRay
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le k
  · exact (Finset.sum_eq_single ⟨0, hr⟩
      (fun j _ hj ↦ by simp [dominantRay, show j.1 ≠ 0 from fun h0 ↦ hj (Fin.ext h0)])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans (by simp [dominantRay])
  · exact (Finset.sum_eq_single ⟨0, hr⟩
      (fun j _ hj ↦ by simp [dominantRay, show j.1 ≠ 0 from fun h0 ↦ hj (Fin.ext h0)])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans (by simp [dominantRay, weylHalfSumCoeff])
  · exact (Finset.sum_eq_single ⟨0, hr⟩
      (fun j _ hj ↦ by simp [dominantRay, show j.1 ≠ 0 from fun h0 ↦ hj (Fin.ext h0)])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)).trans (by simp [dominantRay, htk])
private lemma false_of_le_poly_geom {C0 ρ : ℝ} (C : ℝ) (N : ℕ)
    (hC0 : 0 < C0) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hle : ∀ k : ℕ, C0 ≤ C * ((1 + (k : ℝ)) ^ N * ρ ^ k)) : False := by
  have htend := ((summable_poly_geom hρ0 hρ1 N).mul_left C).tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend
  rcases htend C0 hC0 with ⟨K, hK⟩
  have hdist := hK K le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_pos (lt_of_lt_of_le hC0 (hle K))] at hdist
  linarith [hle K]
private lemma cancel_weyl_and_margin {P0 C base w δ : ℝ} {deg N k : ℕ} (hP0 : 0 ≤ P0)
    (hbase : 0 < base) (hle : (P0 * base ^ (-w)) * ((1 + (k : ℝ)) ^ deg *
      base ^ (-(δ * (k : ℝ)))) ≤ C * ((1 + (k : ℝ)) ^ N * base ^ (-w))) :
    P0 ≤ C * ((1 + (k : ℝ)) ^ N * (base ^ δ) ^ k) := by
  have h1 : (1 : ℝ) ≤ (1 + (k : ℝ)) ^ deg :=
    one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg k))
  have hcW : base ^ (-w) * base ^ w = 1 := by
    rw [← Real.rpow_add hbase, neg_add_cancel, Real.rpow_zero]
  have hcD : base ^ (-(δ * (k : ℝ))) * base ^ (δ * (k : ℝ)) = 1 := by
    rw [← Real.rpow_add hbase, neg_add_cancel, Real.rpow_zero]
  have hpow : base ^ (δ * (k : ℝ)) = (base ^ δ) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hbase)]
  have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle
    (le_of_lt (Real.rpow_pos_of_pos hbase w))) (le_of_lt (Real.rpow_pos_of_pos hbase (δ * (k : ℝ))))
  have hl : (P0 * base ^ (-w)) * ((1 + (k : ℝ)) ^ deg * base ^ (-(δ * (k : ℝ)))) * base ^ w *
      base ^ (δ * (k : ℝ)) = P0 * (1 + (k : ℝ)) ^ deg * (base ^ (-w) * base ^ w) *
        (base ^ (-(δ * (k : ℝ))) * base ^ (δ * (k : ℝ))) := by ring
  have hr : C * ((1 + (k : ℝ)) ^ N * base ^ (-w)) * base ^ w * base ^ (δ * (k : ℝ)) =
      C * ((1 + (k : ℝ)) ^ N * base ^ (δ * (k : ℝ))) * (base ^ (-w) * base ^ w) := by ring
  rw [hl, hr, hcW, hcD, hpow, mul_one, mul_one, mul_one] at hm
  nlinarith
/-- **Rallis-Tower Tail Sharpness Theorem**: for every well-formed dual pairing with rank excess
`e = dim_E W_v - dim_E V_v ≥ 2` and `0 < sourceBound.leadConst`, Harish-Chandra temperedness
transfer fails unconditionally on `U(W_v)`. -/
theorem rallis_tail_fails_transfer {T : SeesawThetaPairing} (hW : IsWellFormedDualPairing T)
    (he : 2 ≤ pairingRankExcessZ T) (hlead : 0 < T.sourceBound.leadConst) :
    ¬ IsTemperedThetaTransfer T := by
  intro ⟨_, hsum, C, N, hC, hbound⟩
  let S := T.sourceSpace
  let W := T.targetSpace
  have hqS : 1 < S.residueCard := hW.1.1.1
  have hbase_gt := one_lt_halfResidueScale hqS
  have hbase_pos := halfResidueScale_pos hqS
  have hpref_pos := weilOscillatorPrefactor_pos hqS hW.2.1
  refine false_of_le_poly_geom C N (mul_pos hpref_pos hlead) (inv_pos.mpr hbase_pos)
    (inv_lt_one_of_one_lt₀ hbase_gt) fun k ↦ ?_
  have hray := dominantRay_props (m := W.hermitianDim) hW.1.2.1.2.2.1 k
  let b := dominantRay W.wittIndex k
  have hle0 := (hsum b hray.1).le_tsum 0 (fun a _ ↦ thetaShellIntegrand_nonneg hqS hW.2.1 hlead b a)
  have hval0 : thetaShellIntegrand T b 0 = weilOscillatorPrefactor T * T.sourceBound.leadConst *
      halfResidueScale S.residueCard ^ (-((S.hermitianDim : ℝ) * (k : ℝ))) := by
    rw [thetaShellIntegrand_eq_dominant T hqS (fun _ _ _ ↦ le_rfl) b]
    unfold excessDecayExponent
    rw [weilOscillatorExponent_zero_left hW.1.1.2.2.2.1 b, weylShellExponent_zero, shellNorm_zero,
      hray.2.2.1, hray.2.2.2.1]
    simp only [Nat.cast_zero, add_zero, one_pow, one_mul, mul_zero, sub_zero]
    rw [mul_assoc (weilOscillatorPrefactor T * T.sourceBound.leadConst), ← Real.rpow_add hbase_pos]
    congr 2
    push_cast
    ring
  have hupper := hbound b hray.1
  unfold thetaMatrixShellIntegral xiShellDecay at hupper
  rw [hW.1.2.2.1, hray.2.2.1, hray.2.2.2.1] at hupper
  rw [hval0] at hle0
  have hmult := mul_le_mul_of_nonneg_right (le_trans hle0 hupper)
    (le_of_lt (Real.rpow_pos_of_pos hbase_pos ((S.hermitianDim : ℝ) * (k : ℝ))))
  rw [mul_assoc (weilOscillatorPrefactor T * T.sourceBound.leadConst),
    ← Real.rpow_add hbase_pos, neg_add_cancel, Real.rpow_zero, mul_one] at hmult
  refine le_trans (by linarith : weilOscillatorPrefactor T * T.sourceBound.leadConst ≤
    C * ((1 + (k : ℝ)) ^ N * (halfResidueScale S.residueCard ^
      (-((((W.hermitianDim : ℤ) - 1) * (k : ℤ) : ℤ) : ℝ)) *
      halfResidueScale S.residueCard ^ ((S.hermitianDim : ℝ) * (k : ℝ))))) ?_
  apply mul_le_mul_of_nonneg_left _ (le_of_lt hC)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.rpow_add hbase_pos, inv_pow, ← Real.rpow_natCast,
    ← Real.rpow_neg (le_of_lt hbase_pos)]
  apply Real.rpow_le_rpow_of_exponent_le (le_of_lt hbase_gt)
  unfold pairingRankExcessZ at he
  have hex_r : (1 : ℝ) ≤ (W.hermitianDim : ℝ) - 1 - (S.hermitianDim : ℝ) := by
    exact_mod_cast (show (1 : ℤ) ≤ (T.targetSpace.hermitianDim : ℤ) - 1 -
      (T.sourceSpace.hermitianDim : ℤ) by omega)
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) k]
/-- Ground Rallis-tower sharpness counterexample (`m = 2, n = 4, e = 2` at `q_v = 3`). -/
theorem not_temperedTransfer_rallisTail : ¬ IsTemperedThetaTransfer rallisTailTwoTheta ∧
      ¬ IsSquareIntegrableThetaTransfer rallisTailTwoTheta := by
  have hnot := rallis_tail_fails_transfer not_regime_near_and_rallis.1
    (show 2 ≤ (skewHermitianRallisU22.hermitianDim : ℤ) - (hermitianU11.hermitianDim : ℤ) by decide)
    (by norm_num [rallisTailTwoTheta, discreteRankTwoBound])
  exact ⟨hnot, fun hsq ↦ hnot hsq.1⟩
/-- **Non-Tempered Langlands Source Sharpness Theorem**: at equal rank `e = 0`, whenever the
source representation has a strictly negative decay margin `δ < 0` exceeding the unitary axis,
Harish-Chandra temperedness transfer fails unconditionally on `U(W_v)`. -/
theorem nontempered_source_fails_transfer {T : SeesawThetaPairing} (hPair : IsEqualRankPairing T)
    (hneg : T.sourceBound.decayMargin < 0) (hlead : 0 < T.sourceBound.leadConst) :
    ¬ IsTemperedThetaTransfer T := by
  intro ⟨_, hsum, C, N, _, hbound⟩
  let S := T.sourceSpace
  let W := T.targetSpace
  have hqS : 1 < S.residueCard := hPair.1.1.1.1
  have hbase_gt := one_lt_halfResidueScale hqS
  have hbase_pos := halfResidueScale_pos hqS
  have hpref_pos := weilOscillatorPrefactor_pos hqS hPair.1.2.1
  refine false_of_le_poly_geom C N (mul_pos hpref_pos hlead) (Real.rpow_pos_of_pos hbase_pos _)
    (Real.rpow_lt_one_of_one_lt_of_neg hbase_gt hneg) fun k ↦ ?_
  have hrA := dominantRay_props (m := S.hermitianDim) hPair.1.1.1.2.2.1 k
  have hrB := dominantRay_props (m := W.hermitianDim) hPair.1.1.2.1.2.2.1 k
  let a := dominantRay S.wittIndex k
  let b := dominantRay W.wittIndex k
  have hex0 : excessDecayExponent S W a b = 0 := by
    rw [excessDecay_eq_levelSet_sum hPair.1.1.1.2.2.2.1 hPair.1.1.2.1.2.2.2.1 hrA.1 hrB.1
      hrA.2.1 hrB.2.1]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [hrA.2.2.2.2 t (Finset.mem_range.mp ht), hrB.2.2.2.2 t (Finset.mem_range.mp ht),
      sub_self, zero_mul]
  have hle_diag := (hsum b hrB.1).le_tsum a
    (fun a' _ ↦ thetaShellIntegrand_nonneg hqS hPair.1.2.1 hlead b a')
  rw [thetaShellIntegrand_eq_dominant T hqS hrA.1 b, hex0, hrA.2.2.1] at hle_diag
  simp only [Int.cast_zero, zero_add] at hle_diag
  have hupper := hbound b hrB.1
  unfold thetaMatrixShellIntegral xiShellDecay at hupper
  rw [hPair.1.1.2.2.1, hrB.2.2.1] at hupper
  exact cancel_weyl_and_margin (le_of_lt (mul_pos hpref_pos hlead)) hbase_pos
    (le_trans hle_diag hupper)
/-- Ground non-tempered Langlands source sharpness counterexample (`δ = -2 < 0`, `m = 2, e = 0`). -/
theorem not_temperedTransfer_nontempered : ¬ IsTemperedThetaTransfer nontemperedSourceTheta ∧
      ¬ IsSquareIntegrableThetaTransfer nontemperedSourceTheta := by
  have hPair : IsEqualRankPairing nontemperedSourceTheta :=
    ⟨⟨ground_dualPairing_regimes.1, by norm_num [nontemperedSourceTheta], by decide⟩,
      by decide, by decide⟩
  have hnot := nontempered_source_fails_transfer hPair
    (by norm_num [nontemperedSourceTheta, nontemperedLanglandsBound])
    (by norm_num [nontemperedSourceTheta, nontemperedLanglandsBound])
  exact ⟨hnot, fun hsq ↦ hnot hsq.1⟩
end RepresentationTheory.PadicGroups.TemperedThetaTransfer
end
