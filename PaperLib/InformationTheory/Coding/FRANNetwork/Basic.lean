module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# F-RAN with D2D System Model, Physical Layer, and Cross-Layer XOR Coding

This module defines the physical and network-layer foundations for a downlink fog-radio access
network (F-RAN) with out-of-band device-to-device (D2D) communications and instantly decodable
bitwise XOR network coding over $\mathbb{F}_2^L$ (`ZMod 2`):

1. **Physical and Spatial Network Carrier** (`InformationTheory.FRANNetwork`):
   planar Euclidean coordinates in $\mathbb{R}^2$ (`EuclideanSpace ℝ (Fin 2)`) for $N$
   cache-enabled D2D (CE-D2D) transmitters and $U$ receiving users, D2D transmission radius $R$,
   binary file library $\{0, 1\}^L$ over `ZMod 2`, user side-information (`hasFiles`,
   `wantsFiles`), cellular and D2D channel power fading gains, AWGN variance $N_0 > 0$, maximum
   fog access point (F-AP) transmit power $P_{\max}$, fronthaul capacity $C_{\mathrm{fh}}$,
   quality-of-service rate threshold $R_{\mathrm{th}}$, per-F-AP fronthaul fetch limits $l_k$, and
   fractional local cache capacity $\mu \in [0, 1]$.
2. **Physical-Layer Spatial Coverage, SINR, and Shannon Link Rates**:
   Euclidean D2D coverage zones (`FRANNetwork.d2dCoverage`), cellular and D2D
   interference-plus-noise denominators (`FRANNetwork.fapInterference`,
   `FRANNetwork.d2dInterference`), signal-to-interference-plus-noise ratios (`FRANNetwork.fapSINR`,
   `FRANNetwork.d2dSINR`), Shannon link rates (`FRANNetwork.fapLinkRate`,
   `FRANNetwork.d2dLinkRate`), and fronthaul-constrained fetching rates
   (`FRANNetwork.fronthaulRate`), together with positivity, monotonicity/antitonicity in F-AP
   transmit powers, and rate upper bounds.
3. **Bitwise XOR Network Coding and Instant Decodability**:
   bitwise XOR packet formation (`FRANNetwork.xorPacket`), exact algebraic decoding identity over
   `ZMod 2` (`FRANNetwork.xorPacket_add_erase_eq`), user-level instant decodability predicate
   (`FRANNetwork.IsInstantlyDecodableFor`), side-information recovery
   (`FRANNetwork.exists_file_xorPacket_decode_of_isInstantlyDecodableFor`), and a concrete
   non-degenerate network decoding witness (`FRANNetwork.exists_franNetwork_decoding_witness`).

## Main declarations

- `InformationTheory.FRANNetwork`: downlink F-RAN with D2D wireless network carrier.
- `InformationTheory.FRANNetwork.d2dCoverage`, `InformationTheory.FRANNetwork.d2dCoverage_def`,
  `InformationTheory.FRANNetwork.mem_d2dCoverage_iff`: Euclidean D2D coverage zone.
- `InformationTheory.FRANNetwork.fapInterference`,
  `InformationTheory.FRANNetwork.noiseVar_le_fapInterference`,
  `InformationTheory.FRANNetwork.fapInterference_pos`,
  `InformationTheory.FRANNetwork.fapInterference_update_self`,
  `InformationTheory.FRANNetwork.fapInterference_le_update_other`,
  `InformationTheory.FRANNetwork.fapSINR`, `InformationTheory.FRANNetwork.fapSINR_nonneg`:
  cellular interference-plus-noise and SINR.
- `InformationTheory.FRANNetwork.d2dInterference`,
  `InformationTheory.FRANNetwork.noiseVar_le_d2dInterference`,
  `InformationTheory.FRANNetwork.d2dInterference_pos`,
  `InformationTheory.FRANNetwork.d2dSINR`, `InformationTheory.FRANNetwork.d2dSINR_nonneg`:
  D2D interference-plus-noise and SINR.
- `InformationTheory.FRANNetwork.fapLinkRate`,
  `InformationTheory.FRANNetwork.fapLinkRate_nonneg`,
  `InformationTheory.FRANNetwork.fapLinkRate_mono_self`,
  `InformationTheory.FRANNetwork.fapLinkRate_anti_other`,
  `InformationTheory.FRANNetwork.d2dLinkRate`,
  `InformationTheory.FRANNetwork.d2dLinkRate_nonneg`,
  `InformationTheory.FRANNetwork.fronthaulRate`,
  `InformationTheory.FRANNetwork.fronthaulRate_nonneg`,
  `InformationTheory.FRANNetwork.fronthaulRate_le_fronthaulCap`,
  `InformationTheory.FRANNetwork.fronthaulRate_le_fapLinkRate`:
  cellular, D2D, and fronthaul-constrained Shannon link rates.
- `InformationTheory.FRANNetwork.xorPacket`, `InformationTheory.FRANNetwork.xorPacket_empty`,
  `InformationTheory.FRANNetwork.xorPacket_singleton`,
  `InformationTheory.FRANNetwork.xorPacket_add_erase_eq`,
  `InformationTheory.FRANNetwork.IsInstantlyDecodableFor`,
  `InformationTheory.FRANNetwork.isInstantlyDecodableFor_iff`,
  `InformationTheory.FRANNetwork.isInstantlyDecodableFor_iff_card_inter_eq_one`,
  `InformationTheory.FRANNetwork.erase_subset_hasFiles_of_isInstantlyDecodableFor`,
  `InformationTheory.FRANNetwork.exists_file_xorPacket_decode_of_isInstantlyDecodableFor`,
  `InformationTheory.FRANNetwork.exists_franNetwork_decoding_witness`:
  bitwise XOR coding, instant decodability, and concrete witness.
-/

public section

open Finset Real

namespace InformationTheory

/-! ### 1. Physical and Spatial F-RAN with D2D Network Carrier -/

/-- Downlink fog-radio access network (F-RAN) with `K` fog access points (F-APs), `N`
cache-enabled device-to-device (CE-D2D) transmitters, `U` receiving users, and a library of `F`
binary files of length `L` bits over `ZMod 2`. -/
@[ext]
structure FRANNetwork (K N U F L : ℕ) where
  /-- Planar Euclidean coordinates of the `N` CE-D2D transmitters. -/
  d2dPos : Fin N → EuclideanSpace ℝ (Fin 2)
  /-- Planar Euclidean coordinates of the `U` receiving users. -/
  userPos : Fin U → EuclideanSpace ℝ (Fin 2)
  /-- Maximum D2D transmission radius `R`. -/
  d2dRadius : ℝ
  /-- Nonnegativity of the D2D transmission radius. -/
  d2dRadius_nonneg : 0 ≤ d2dRadius
  /-- Binary file library of `F` files, each a bit-vector of length `L` over `ZMod 2`. -/
  files : Fin F → (Fin L → ZMod 2)
  /-- Set of files already downloaded (`Has` set) by each receiving user `u`. -/
  hasFiles : Fin U → Finset (Fin F)
  /-- Set of files requested (`Wants` set) by each receiving user `u`. -/
  wantsFiles : Fin U → Finset (Fin F)
  /-- Cellular channel power fading gain `|h_{k,u}|^2` between F-AP `k` and user `u`. -/
  fapGain : Fin K → Fin U → ℝ
  /-- Nonnegativity of cellular channel fading gains. -/
  fapGain_nonneg : ∀ k u, 0 ≤ fapGain k u
  /-- D2D channel power fading gain `|H_{n,u}|^2` between CE-D2D user `n` and user `u`. -/
  d2dGain : Fin N → Fin U → ℝ
  /-- Nonnegativity of D2D channel fading gains. -/
  d2dGain_nonneg : ∀ n u, 0 ≤ d2dGain n u
  /-- Fixed transmit power `Q_n` of each CE-D2D transmitter `n`. -/
  d2dPower : Fin N → ℝ
  /-- Nonnegativity of CE-D2D transmit powers. -/
  d2dPower_nonneg : ∀ n, 0 ≤ d2dPower n
  /-- Additive white Gaussian noise variance `N_0`. -/
  noiseVar : ℝ
  /-- Strict positivity of the noise variance `N_0 > 0`. -/
  noiseVar_pos : 0 < noiseVar
  /-- Maximum cellular transmit power `P_max` per F-AP. -/
  maxFapPower : ℝ
  /-- Nonnegativity of maximum F-AP transmit power. -/
  maxFapPower_nonneg : 0 ≤ maxFapPower
  /-- Capacity `C_fh` of each F-AP fronthaul link in bits per second. -/
  fronthaulCap : ℝ
  /-- Nonnegativity of fronthaul capacity. -/
  fronthaulCap_nonneg : 0 ≤ fronthaulCap
  /-- Minimum required quality-of-service transmission rate `R_th`. -/
  rateThresh : ℝ
  /-- Nonnegativity of the QoS rate threshold. -/
  rateThresh_nonneg : 0 ≤ rateThresh
  /-- Maximum number `l_k` of missing file requests fetched over fronthaul by F-AP `k`. -/
  fronthaulLimit : Fin K → ℕ
  /-- Fractional local cache size `μ ∈ [0, 1]`. -/
  cacheFrac : ℝ
  /-- Nonnegativity of fractional cache size. -/
  cacheFrac_nonneg : 0 ≤ cacheFrac
  /-- Upper bound `μ ≤ 1` on fractional cache size. -/
  cacheFrac_le_one : cacheFrac ≤ 1

namespace FRANNetwork

variable {K N U F L : ℕ}

/-! ### 2. Physical-Layer Spatial Coverage, SINR, and Shannon Link Rates -/

section PhysicalLayer

/-- The set `A_n` of receiving users within the Euclidean transmission range `R` of CE-D2D
transmitter `n`. -/
noncomputable def d2dCoverage (net : FRANNetwork K N U F L) (n : Fin N) : Finset (Fin U) :=
  Finset.univ.filter fun u ↦ dist (net.d2dPos n) (net.userPos u) ≤ net.d2dRadius

/-- Definitional unfolding of `d2dCoverage`. -/
lemma d2dCoverage_def (net : FRANNetwork K N U F L) (n : Fin N) :
    d2dCoverage net n =
      Finset.univ.filter fun u ↦ dist (net.d2dPos n) (net.userPos u) ≤ net.d2dRadius := by
  rfl

/-- Membership characterization for `d2dCoverage`. -/
@[simp, grind =]
theorem mem_d2dCoverage_iff {net : FRANNetwork K N U F L} {n : Fin N} {u : Fin U} :
    u ∈ d2dCoverage net n ↔ dist (net.d2dPos n) (net.userPos u) ≤ net.d2dRadius := by
  simp [d2dCoverage]

/-- Interference-plus-noise denominator `∑_{k' ≠ k} P_{k'} |h_{k',u}|^2 + N_0` at user `u` for
cellular transmission from F-AP `k` under power vector `P`. -/
def fapInterference (net : FRANNetwork K N U F L) (P : Fin K → ℝ) (k : Fin K) (u : Fin U) : ℝ :=
  (∑ k' ∈ Finset.univ.erase k, P k' * net.fapGain k' u) + net.noiseVar

/-- Definitional unfolding of `fapInterference`. -/
lemma fapInterference_def (net : FRANNetwork K N U F L) (P : Fin K → ℝ) (k : Fin K)
    (u : Fin U) :
    fapInterference net P k u =
      (∑ k' ∈ Finset.univ.erase k, P k' * net.fapGain k' u) + net.noiseVar := by
  rfl

/-- For nonnegative F-AP transmit powers, the cellular interference-plus-noise denominator is at
least `N_0`. -/
theorem noiseVar_le_fapInterference (net : FRANNetwork K N U F L) {P : Fin K → ℝ}
    (hP : ∀ k', 0 ≤ P k') (k : Fin K) (u : Fin U) :
    net.noiseVar ≤ fapInterference net P k u := by
  rw [fapInterference_def]
  have hsum : 0 ≤ ∑ k' ∈ Finset.univ.erase k, P k' * net.fapGain k' u :=
    Finset.sum_nonneg fun k' _ ↦ mul_nonneg (hP k') (net.fapGain_nonneg k' u)
  linarith

/-- Strict positivity of `fapInterference` under nonnegative powers. -/
theorem fapInterference_pos (net : FRANNetwork K N U F L) {P : Fin K → ℝ}
    (hP : ∀ k', 0 ≤ P k') (k : Fin K) (u : Fin U) :
    0 < fapInterference net P k u :=
  lt_of_lt_of_le net.noiseVar_pos (noiseVar_le_fapInterference net hP k u)

/-- Updating F-AP `k`'s own transmit power leaves `fapInterference net P k u` unchanged. -/
theorem fapInterference_update_self (net : FRANNetwork K N U F L) (P : Fin K → ℝ)
    (k : Fin K) (p : ℝ) (u : Fin U) :
    fapInterference net (Function.update P k p) k u = fapInterference net P k u := by
  rw [fapInterference_def, fapInterference_def]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Increasing another F-AP `k'`'s transmit power (`k' ≠ k`) monotonically increases
`fapInterference net P k u`. -/
theorem fapInterference_le_update_other (net : FRANNetwork K N U F L) (P : Fin K → ℝ)
    {k k' : Fin K} {p' : ℝ} (hp' : P k' ≤ p') (u : Fin U) :
    fapInterference net P k u ≤ fapInterference net (Function.update P k' p') k u := by
  rw [fapInterference_def, fapInterference_def]
  have hsum : ∑ j ∈ Finset.univ.erase k, P j * net.fapGain j u ≤
      ∑ j ∈ Finset.univ.erase k, Function.update P k' p' j * net.fapGain j u := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hjk : j = k'
    · subst hjk
      simp only [Function.update_self]
      exact mul_le_mul_of_nonneg_right hp' (net.fapGain_nonneg j u)
    · rw [Function.update_of_ne hjk]
  linarith

/-- Cellular signal-to-interference-plus-noise ratio (SINR) `γ_{k,u}` between F-AP `k` and user
`u` under power allocation `P`. -/
noncomputable def fapSINR (net : FRANNetwork K N U F L) (P : Fin K → ℝ) (k : Fin K) (u : Fin U) :
    ℝ :=
  (P k * net.fapGain k u) / fapInterference net P k u

/-- Definitional unfolding of `fapSINR`. -/
lemma fapSINR_def (net : FRANNetwork K N U F L) (P : Fin K → ℝ) (k : Fin K) (u : Fin U) :
    fapSINR net P k u = (P k * net.fapGain k u) / fapInterference net P k u := by
  rfl

/-- Nonnegativity of `fapSINR` under nonnegative F-AP transmit powers. -/
theorem fapSINR_nonneg (net : FRANNetwork K N U F L) {P : Fin K → ℝ}
    (hP : ∀ k', 0 ≤ P k') (k : Fin K) (u : Fin U) :
    0 ≤ fapSINR net P k u :=
  div_nonneg (mul_nonneg (hP k) (net.fapGain_nonneg k u)) (fapInterference_pos net hP k u).le

/-- Interference-plus-noise denominator `∑_{n' ≠ n} Q_{n'} |H_{n',u}|^2 + N_0` at user `u` for
D2D transmission from CE-D2D user `n`. -/
def d2dInterference (net : FRANNetwork K N U F L) (n : Fin N) (u : Fin U) : ℝ :=
  (∑ n' ∈ Finset.univ.erase n, net.d2dPower n' * net.d2dGain n' u) + net.noiseVar

/-- Definitional unfolding of `d2dInterference`. -/
lemma d2dInterference_def (net : FRANNetwork K N U F L) (n : Fin N) (u : Fin U) :
    d2dInterference net n u =
      (∑ n' ∈ Finset.univ.erase n, net.d2dPower n' * net.d2dGain n' u) + net.noiseVar := by
  rfl

/-- Lower bound `N_0 ≤ d2dInterference net n u` on the D2D interference-plus-noise denominator. -/
theorem noiseVar_le_d2dInterference (net : FRANNetwork K N U F L) (n : Fin N) (u : Fin U) :
    net.noiseVar ≤ d2dInterference net n u := by
  rw [d2dInterference_def]
  have hsum : 0 ≤ ∑ n' ∈ Finset.univ.erase n, net.d2dPower n' * net.d2dGain n' u :=
    Finset.sum_nonneg fun n' _ ↦ mul_nonneg (net.d2dPower_nonneg n') (net.d2dGain_nonneg n' u)
  linarith

/-- Strict positivity of `d2dInterference`. -/
theorem d2dInterference_pos (net : FRANNetwork K N U F L) (n : Fin N) (u : Fin U) :
    0 < d2dInterference net n u :=
  lt_of_lt_of_le net.noiseVar_pos (noiseVar_le_d2dInterference net n u)

/-- D2D signal-to-interference-plus-noise ratio (SINR) `γ_{n,u}` between CE-D2D user `n` and
receiving user `u`. -/
noncomputable def d2dSINR (net : FRANNetwork K N U F L) (n : Fin N) (u : Fin U) : ℝ :=
  (net.d2dPower n * net.d2dGain n u) / d2dInterference net n u

/-- Definitional unfolding of `d2dSINR`. -/
lemma d2dSINR_def (net : FRANNetwork K N U F L) (n : Fin N) (u : Fin U) :
    d2dSINR net n u = (net.d2dPower n * net.d2dGain n u) / d2dInterference net n u := by
  rfl

/-- Nonnegativity of `d2dSINR`. -/
theorem d2dSINR_nonneg (net : FRANNetwork K N U F L) (n : Fin N) (u : Fin U) :
    0 ≤ d2dSINR net n u :=
  div_nonneg (mul_nonneg (net.d2dPower_nonneg n) (net.d2dGain_nonneg n u))
    (d2dInterference_pos net n u).le

/-- Achievable cellular data rate `R_{k,u} = log_2(1 + γ_{k,u})` from F-AP `k` to user `u`. -/
noncomputable def fapLinkRate (net : FRANNetwork K N U F L) (P : Fin K → ℝ) (k : Fin K)
    (u : Fin U) : ℝ :=
  Real.logb 2 (1 + fapSINR net P k u)

/-- Definitional unfolding of `fapLinkRate`. -/
lemma fapLinkRate_def (net : FRANNetwork K N U F L) (P : Fin K → ℝ) (k : Fin K) (u : Fin U) :
    fapLinkRate net P k u = Real.logb 2 (1 + fapSINR net P k u) := by
  rfl

/-- Nonnegativity of `fapLinkRate` under nonnegative F-AP transmit powers. -/
theorem fapLinkRate_nonneg (net : FRANNetwork K N U F L) {P : Fin K → ℝ}
    (hP : ∀ k', 0 ≤ P k') (k : Fin K) (u : Fin U) :
    0 ≤ fapLinkRate net P k u := by
  rw [fapLinkRate_def]
  exact Real.logb_nonneg one_lt_two (by linarith [fapSINR_nonneg net hP k u])

/-- Increasing F-AP `k`'s own transmit power (while keeping other powers fixed and nonnegative)
monotonically increases `fapLinkRate net P k u`. -/
theorem fapLinkRate_mono_self (net : FRANNetwork K N U F L) {P : Fin K → ℝ}
    (hP : ∀ k', 0 ≤ P k') (k : Fin K) {p' : ℝ} (hp' : P k ≤ p') (u : Fin U) :
    fapLinkRate net P k u ≤ fapLinkRate net (Function.update P k p') k u := by
  rw [fapLinkRate_def, fapLinkRate_def]
  refine Real.logb_le_logb_of_le one_lt_two (by linarith [fapSINR_nonneg net hP k u]) ?_
  rw [fapSINR_def, fapSINR_def, fapInterference_update_self, Function.update_self]
  have hden := fapInterference_pos net hP k u
  gcongr
  exact net.fapGain_nonneg k u

/-- Increasing an interfering F-AP `k'`'s transmit power (`k' ≠ k`) monotonically decreases
`fapLinkRate net P k u`. -/
theorem fapLinkRate_anti_other (net : FRANNetwork K N U F L) {P : Fin K → ℝ}
    (hP : ∀ j, 0 ≤ P j) {k k' : Fin K} (hne : k' ≠ k) {p' : ℝ} (hp' : P k' ≤ p') (u : Fin U) :
    fapLinkRate net (Function.update P k' p') k u ≤ fapLinkRate net P k u := by
  rw [fapLinkRate_def, fapLinkRate_def]
  have hP' : ∀ j, 0 ≤ Function.update P k' p' j := fun j ↦ by
    by_cases hjk : j = k'
    · subst hjk
      simpa using (hP j).trans hp'
    · simpa [Function.update_of_ne hjk] using hP j
  have hden_le := fapInterference_le_update_other net P (k := k) hp' u
  refine Real.logb_le_logb_of_le one_lt_two (by linarith [fapSINR_nonneg net hP' k u]) ?_
  rw [fapSINR_def, fapSINR_def, Function.update_of_ne hne.symm]
  have hnum_nn : 0 ≤ P k * net.fapGain k u := mul_nonneg (hP k) (net.fapGain_nonneg k u)
  have hden_pos : 0 < fapInterference net P k u := fapInterference_pos net hP k u
  linarith [div_le_div_of_nonneg_left hnum_nn hden_pos hden_le]

/-- Achievable D2D data rate `C_{n,u} = log_2(1 + γ_{n,u})` from CE-D2D user `n` to user `u`. -/
noncomputable def d2dLinkRate (net : FRANNetwork K N U F L) (n : Fin N) (u : Fin U) : ℝ :=
  Real.logb 2 (1 + d2dSINR net n u)

/-- Definitional unfolding of `d2dLinkRate`. -/
lemma d2dLinkRate_def (net : FRANNetwork K N U F L) (n : Fin N) (u : Fin U) :
    d2dLinkRate net n u = Real.logb 2 (1 + d2dSINR net n u) := by
  rfl

/-- Nonnegativity of `d2dLinkRate`. -/
theorem d2dLinkRate_nonneg (net : FRANNetwork K N U F L) (n : Fin N) (u : Fin U) :
    0 ≤ d2dLinkRate net n u := by
  rw [d2dLinkRate_def]
  exact Real.logb_nonneg one_lt_two (by linarith [d2dSINR_nonneg net n u])

/-- Effective fronthaul-constrained fetching rate `min(C_fh, R_{k,u})` when F-AP `k` fetches a
missed file over the fronthaul link. -/
noncomputable def fronthaulRate (net : FRANNetwork K N U F L) (P : Fin K → ℝ) (k : Fin K)
    (u : Fin U) : ℝ :=
  min net.fronthaulCap (fapLinkRate net P k u)

/-- Definitional unfolding of `fronthaulRate`. -/
lemma fronthaulRate_def (net : FRANNetwork K N U F L) (P : Fin K → ℝ) (k : Fin K) (u : Fin U) :
    fronthaulRate net P k u = min net.fronthaulCap (fapLinkRate net P k u) := by
  rfl

/-- Nonnegativity of `fronthaulRate` under nonnegative F-AP transmit powers. -/
theorem fronthaulRate_nonneg (net : FRANNetwork K N U F L) {P : Fin K → ℝ}
    (hP : ∀ k', 0 ≤ P k') (k : Fin K) (u : Fin U) :
    0 ≤ fronthaulRate net P k u :=
  le_min net.fronthaulCap_nonneg (fapLinkRate_nonneg net hP k u)

/-- Upper bound `fronthaulRate net P k u ≤ net.fronthaulCap`. -/
theorem fronthaulRate_le_fronthaulCap (net : FRANNetwork K N U F L) (P : Fin K → ℝ) (k : Fin K)
    (u : Fin U) :
    fronthaulRate net P k u ≤ net.fronthaulCap :=
  min_le_left _ _

/-- Upper bound `fronthaulRate net P k u ≤ fapLinkRate net P k u`. -/
theorem fronthaulRate_le_fapLinkRate (net : FRANNetwork K N U F L) (P : Fin K → ℝ) (k : Fin K)
    (u : Fin U) :
    fronthaulRate net P k u ≤ fapLinkRate net P k u :=
  min_le_right _ _

end PhysicalLayer

/-! ### 3. Bitwise XOR Network Coding and Instant Decodability -/

section NetworkCoding

/-- Bitwise XOR combination `⊕_{f ∈ κ} m_f` in `(Fin L → ZMod 2)` of a subset `κ` of files. -/
def xorPacket (net : FRANNetwork K N U F L) (κ : Finset (Fin F)) : Fin L → ZMod 2 :=
  ∑ f ∈ κ, net.files f

/-- Definitional unfolding of `xorPacket`. -/
lemma xorPacket_def (net : FRANNetwork K N U F L) (κ : Finset (Fin F)) :
    xorPacket net κ = ∑ f ∈ κ, net.files f := by
  rfl

/-- Empty file combination produces the zero bit-vector. -/
@[simp, grind =]
theorem xorPacket_empty (net : FRANNetwork K N U F L) :
    xorPacket net ∅ = 0 := by
  simp [xorPacket_def]

/-- Singleton file combination returns that file's bit-vector. -/
@[simp, grind =]
theorem xorPacket_singleton (net : FRANNetwork K N U F L) (f : Fin F) :
    xorPacket net {f} = net.files f := by
  simp [xorPacket_def]

/-- Exact bitwise XOR instant decoding: if file `f` belongs to the transmitted combination `κ`,
XORing `xorPacket net κ` with the side-information combination `xorPacket net (κ.erase f)` recovers
`net.files f` bit-for-bit. -/
theorem xorPacket_add_erase_eq {net : FRANNetwork K N U F L} {κ : Finset (Fin F)} {f : Fin F}
    (hf : f ∈ κ) :
    xorPacket net κ + xorPacket net (κ.erase f) = net.files f := by
  rw [xorPacket_def, xorPacket_def, ← Finset.add_sum_erase _ _ hf, add_assoc]
  have htwo : ∀ x : ZMod 2, x + x = 0 := by decide
  have hzero : (∑ g ∈ κ.erase f, net.files g) + ∑ g ∈ κ.erase f, net.files g = 0 := by
    ext i
    simp only [Pi.add_apply, Pi.zero_apply]
    exact htwo _
  rw [hzero, add_zero]

/-- Instant decodability condition for user `u` receiving file combination `κ`: `κ` contains
exactly one file requested by `u`, and every other file in `κ` is already in `u`'s `Has` set. -/
def IsInstantlyDecodableFor (net : FRANNetwork K N U F L) (u : Fin U)
    (κ : Finset (Fin F)) : Prop :=
  (κ ∩ net.wantsFiles u).card = 1 ∧ κ \ net.wantsFiles u ⊆ net.hasFiles u

/-- Definitional unfolding of `IsInstantlyDecodableFor`. -/
lemma isInstantlyDecodableFor_def (net : FRANNetwork K N U F L) (u : Fin U)
    (κ : Finset (Fin F)) :
    IsInstantlyDecodableFor net u κ =
      ((κ ∩ net.wantsFiles u).card = 1 ∧ κ \ net.wantsFiles u ⊆ net.hasFiles u) := by
  rfl

/-- Equivalence characterization of `IsInstantlyDecodableFor`. -/
@[simp, grind =]
theorem isInstantlyDecodableFor_iff (net : FRANNetwork K N U F L) (u : Fin U)
    (κ : Finset (Fin F)) :
    IsInstantlyDecodableFor net u κ ↔
      (κ ∩ net.wantsFiles u).card = 1 ∧ κ \ net.wantsFiles u ⊆ net.hasFiles u := by
  rfl

/-- When user `u`'s `Has` and `Wants` sets cover the file frame, `(κ ∩ W_u).card = 1` is equivalent
to full instant decodability `IsInstantlyDecodableFor net u κ`. -/
theorem isInstantlyDecodableFor_iff_card_inter_eq_one {net : FRANNetwork K N U F L} {u : Fin U}
    (hcover : net.hasFiles u ∪ net.wantsFiles u = Finset.univ) (κ : Finset (Fin F)) :
    IsInstantlyDecodableFor net u κ ↔ (κ ∩ net.wantsFiles u).card = 1 := by
  rw [isInstantlyDecodableFor_iff]
  refine ⟨And.left, fun hcard ↦ ⟨hcard, fun f hf ↦ ?_⟩⟩
  rw [Finset.mem_sdiff] at hf
  have huniv : f ∈ net.hasFiles u ∪ net.wantsFiles u := hcover ▸ Finset.mem_univ f
  exact (Finset.mem_union.mp huniv).resolve_right hf.2

/-- If `IsInstantlyDecodableFor net u κ` holds and `f ∈ κ ∩ net.wantsFiles u`, then all remaining
files `κ.erase f` lie in `net.hasFiles u`, allowing user `u` to recover `net.files f` via XOR. -/
theorem erase_subset_hasFiles_of_isInstantlyDecodableFor {net : FRANNetwork K N U F L}
    {u : Fin U} {κ : Finset (Fin F)} (hdec : IsInstantlyDecodableFor net u κ)
    {f : Fin F} (hf : f ∈ κ ∩ net.wantsFiles u) :
    κ.erase f ⊆ net.hasFiles u := by
  rw [isInstantlyDecodableFor_iff] at hdec
  intro g hg
  rw [Finset.mem_erase] at hg
  have hg_not_wants : g ∉ net.wantsFiles u := fun hgw ↦
    hg.1 (Finset.card_le_one.mp hdec.1.le g (Finset.mem_inter.mpr ⟨hg.2, hgw⟩) f hf)
  exact hdec.2 (Finset.mem_sdiff.mpr ⟨hg.2, hg_not_wants⟩)

/-- Existence and exact algebraic recovery of the unique requested file when `κ` is instantly
decodable for user `u`. -/
theorem exists_file_xorPacket_decode_of_isInstantlyDecodableFor {net : FRANNetwork K N U F L}
    {u : Fin U} {κ : Finset (Fin F)} (hdec : IsInstantlyDecodableFor net u κ) :
    ∃ f ∈ κ ∩ net.wantsFiles u,
      κ.erase f ⊆ net.hasFiles u ∧
        xorPacket net κ + xorPacket net (κ.erase f) = net.files f := by
  have hcard : (κ ∩ net.wantsFiles u).card = 1 := (isInstantlyDecodableFor_iff net u κ).mp hdec |>.1
  obtain ⟨f, hf⟩ := Finset.card_eq_one.mp hcard
  have hfmem : f ∈ κ ∩ net.wantsFiles u := hf ▸ Finset.mem_singleton_self f
  exact ⟨f, hfmem, erase_subset_hasFiles_of_isInstantlyDecodableFor hdec hfmem,
    xorPacket_add_erase_eq (Finset.mem_inter.mp hfmem).1⟩

end NetworkCoding

/-! ### 4. Non-Degenerate Concrete Decoding Witness -/

section ConcreteWitness

private noncomputable def witnessFRANNetwork : FRANNetwork 2 2 3 3 2 where
  d2dPos := ![!₂[1, 0], !₂[-1, 0]]
  userPos := ![!₂[2, 0], !₂[-2, 0], !₂[0, 1]]
  d2dRadius := 2
  d2dRadius_nonneg := by norm_num
  files := ![![1, 0], ![0, 1], ![1, 1]]
  hasFiles := ![{1}, {0}, {0, 1}]
  wantsFiles := ![{0}, {1}, {2}]
  fapGain := fun k u ↦ if (k : ℕ) = (u : ℕ) % 2 then 4 else 1
  fapGain_nonneg := fun k u ↦ by split_ifs <;> norm_num
  d2dGain := fun n u ↦ if (n : ℕ) = (u : ℕ) % 2 then 4 else 1
  d2dGain_nonneg := fun n u ↦ by split_ifs <;> norm_num
  d2dPower := fun _ ↦ 1
  d2dPower_nonneg := fun _ ↦ by norm_num
  noiseVar := 1
  noiseVar_pos := by norm_num
  maxFapPower := 4
  maxFapPower_nonneg := by norm_num
  fronthaulCap := 10
  fronthaulCap_nonneg := by norm_num
  rateThresh := 1
  rateThresh_nonneg := by norm_num
  fronthaulLimit := fun _ ↦ 1
  cacheFrac := 2 / 3
  cacheFrac_nonneg := by norm_num
  cacheFrac_le_one := by norm_num

/-- Non-degenerate concrete witness exhibiting a valid power allocation, D2D spatial coverage,
strictly positive cellular and D2D Shannon link rates, distinct binary files, and instant bitwise
XOR packet decoding. -/
theorem exists_franNetwork_decoding_witness :
    ∃ (net : FRANNetwork 2 2 3 3 2) (P : Fin 2 → ℝ),
      (∀ k, 0 < P k ∧ P k ≤ net.maxFapPower) ∧
      (0 : Fin 3) ∈ net.d2dCoverage 0 ∧
      0 < net.fapLinkRate P 0 0 ∧
      0 < net.d2dLinkRate 0 0 ∧
      net.files 0 ≠ net.files 1 ∧
      net.IsInstantlyDecodableFor 0 {0, 1} ∧
      net.xorPacket {0, 1} + net.xorPacket (({0, 1} : Finset (Fin 3)).erase 0) =
        net.files 0 := by
  let P : Fin 2 → ℝ := fun _ ↦ 2
  refine ⟨witnessFRANNetwork, P, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    norm_num [P, witnessFRANNetwork]
  · rw [mem_d2dCoverage_iff, PiLp.dist_eq_of_L2]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num [witnessFRANNetwork], ?_⟩
    simp only [Fin.sum_univ_two, Real.dist_eq, witnessFRANNetwork]
    norm_num
  · have hP_nn : ∀ k', 0 ≤ P k' := fun _ ↦ by norm_num
    have hpos : 0 < 1 + witnessFRANNetwork.fapSINR P 0 0 := by
      linarith [witnessFRANNetwork.fapSINR_nonneg hP_nn 0 0]
    rw [fapLinkRate_def, Real.lt_logb_iff_rpow_lt one_lt_two hpos]
    norm_num [fapSINR_def, fapInterference_def, Fin.sum_univ_two, P, witnessFRANNetwork]
  · have hpos : 0 < 1 + witnessFRANNetwork.d2dSINR 0 0 := by
      linarith [witnessFRANNetwork.d2dSINR_nonneg 0 0]
    rw [d2dLinkRate_def, Real.lt_logb_iff_rpow_lt one_lt_two hpos]
    norm_num [d2dSINR_def, d2dInterference_def, Fin.sum_univ_two, witnessFRANNetwork]
  · decide
  · rw [isInstantlyDecodableFor_iff]
    simp only [witnessFRANNetwork, Matrix.cons_val_zero]
    decide
  · exact xorPacket_add_erase_eq (by decide)

end ConcreteWitness

end FRANNetwork

end InformationTheory
