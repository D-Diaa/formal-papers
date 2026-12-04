module

public import PaperLib.Computability.TuringDegree.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order

import PaperLib.Computability.TuringDegree.DeltaTwo
import PaperLib.Dynamics.Minimal.EllisSemigroup.AuslanderEllis
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UniformSpace.DiscreteUniformity
import Mathlib.Topology.UniformSpace.Pi
import TauCeti.Computability.Hierarchy.Closure

/-!
# Symbolic Subshifts, Joint Return Times, and Effective Minimal Subshifts in Three Jumps

This module develops symbolic shift dynamics on one-sided sequences `ℕ → α` and finite-palette
colorings `ℕ → Fin r`, establishing classical joint-return existence via the Auslander–Ellis
theorem, an effective minimal subshift construction inside the `ω`-limit set at three Turing jumps
above the coloring graph, and sharpness of proximality within minimal limit subshifts.

## Main declarations

* `Computability.SymbolicSubshift.shiftSeq`, `AgreesUpTo`, `IsUniformlyRecurrent`, `AreProximal`,
  `HasJointReturn`, `hasJointReturn_of_uniformlyRecurrent_of_proximal`: left shift action, prefix
  agreement, uniform recurrence, symbolic proximality, and the symbolic joint-return theorem.
* `Computability.SymbolicSubshift.exists_uniformlyRecurrent_proximal_fin`,
  `exists_hasJointReturn_fin`: Auslander–Ellis joint-return existence over finite palettes.
* `Computability.SymbolicSubshift.MemOmegaLimit`, `cGraph`, `OccursInfinitelyOften`,
  `occursInfOftenCodes`, `turingReducible_occursInfOftenCodes_jump_jump`: `ω`-limit characterization
  and two-jump Turing reducibility of infinitely-occurring words.
* `Computability.SymbolicSubshift.minimalLimitSubshift`, `minimalLimitSubshift_nonempty`,
  `isClosed_minimalLimitSubshift`, `eq_minimalLimitSubshift_of_subset`,
  `isUniformlyRecurrent_of_mem_minimalLimitSubshift`,
  `turingReducible_subshiftWordCodes_minimalLimitSubshift`: three-jump minimal limit subshift.
* `Computability.SymbolicSubshift.WordWindowSpec`, `MatchesWindow`, `transientPrefixSpec`,
  `shiftedAltSpec`, `eventualAltColoring`, `altZeroOne`, `altOneZero`,
  `mem_minimalLimitSubshift_altZeroOne_and_not_hasJointReturn`: window specifications and the
  alternating `2`-coloring counterexample separating `ω`-limit minimality from proximality.

## References

* A. R. Blass, J. L. Hirst, and S. G. Simpson, *Logical analysis of some theorems of combinatorics
  and topological dynamics*, Contemporary Mathematics **65** (1987), 125–156.
* H. Furstenberg, *Recurrence in Ergodic Theory and Combinatorial Number Theory*, Princeton
  University Press, 1981.
-/

@[expose] public section

namespace Computability.SymbolicSubshift

open scoped Computability Topology Uniformity
open Denumerable Encodable Filter Function Set UniformSpace TauCeti.ArithmeticalHierarchy
open PaperLib.ArithmeticalHierarchy

/-! ### 1. Shift space, prefix agreement, uniform recurrence, proximality, and joint return -/

/-- Left shift of a one-sided sequence `x : ℕ → α` by `k` positions. -/
def shiftSeq {α : Type*} (k : ℕ) (x : ℕ → α) : ℕ → α := fun n ↦ x (k + n)

/-- Pointwise evaluation of `shiftSeq k x` at index `n`. -/
@[scoped simp] theorem shiftSeq_apply {α : Type*} (k : ℕ) (x : ℕ → α) (n : ℕ) :
    shiftSeq k x n = x (k + n) := rfl

/-- Shifting by `0` is the identity on `ℕ → α`. -/
@[scoped simp] theorem shiftSeq_zero {α : Type*} (x : ℕ → α) : shiftSeq 0 x = x :=
  funext fun n ↦ congrArg x (Nat.zero_add n)

/-- Iterated shifts compose additively via `shiftSeq j (shiftSeq k x) = shiftSeq (j + k) x`. -/
@[scoped simp] theorem shiftSeq_add {α : Type*} (j k : ℕ) (x : ℕ → α) :
    shiftSeq j (shiftSeq k x) = shiftSeq (j + k) x :=
  funext fun _ ↦ congrArg x (by omega)

/-- Two sequences `x, y : ℕ → α` agree on their initial prefix of length `L`. -/
def AgreesUpTo {α : Type*} (L : ℕ) (x y : ℕ → α) : Prop := ∀ m < L, x m = y m

/-- Every pair of sequences agrees vacuously on the empty prefix of length `0`. -/
@[scoped simp] theorem agreesUpTo_zero {α : Type*} (x y : ℕ → α) : AgreesUpTo 0 x y :=
  fun _ hm ↦ False.elim (Nat.not_lt_zero _ hm)

/-- Prefix agreement of any length `L` is reflexive. -/
theorem agreesUpTo_refl {α : Type*} (L : ℕ) (x : ℕ → α) : AgreesUpTo L x x := fun _ _ ↦ rfl

/-- Prefix agreement of any length `L` is symmetric. -/
theorem AgreesUpTo.symm {α : Type*} {L : ℕ} {x y : ℕ → α} (h : AgreesUpTo L x y) :
    AgreesUpTo L y x := fun m hm ↦ (h m hm).symm

/-- Prefix agreement of any length `L` is transitive. -/
theorem AgreesUpTo.trans {α : Type*} {L : ℕ} {x y z : ℕ → α}
    (hxy : AgreesUpTo L x y) (hyz : AgreesUpTo L y z) : AgreesUpTo L x z :=
  fun m hm ↦ (hxy m hm).trans (hyz m hm)

/-- Prefix agreement is antitone in the prefix length `L`. -/
theorem AgreesUpTo.mono {α : Type*} {L₁ L₂ : ℕ} {x y : ℕ → α}
    (hle : L₁ ≤ L₂) (h : AgreesUpTo L₂ x y) : AgreesUpTo L₁ x y :=
  fun m hm ↦ h m (Nat.lt_of_lt_of_le hm hle)

/-- Agreement on `k + L` coordinates implies agreement of `shiftSeq k` on `L` coordinates. -/
theorem AgreesUpTo.shiftSeq {α : Type*} {k L : ℕ} {x y : ℕ → α}
    (h : AgreesUpTo (k + L) x y) : AgreesUpTo L (shiftSeq k x) (shiftSeq k y) :=
  fun m hm ↦ h (k + m) (Nat.add_lt_add_left hm k)

/-- A sequence `y : ℕ → α` is **uniformly recurrent** if every initial prefix of `y` of length `M`
recurs along `y` with bounded gaps `j ≤ K`. -/
def IsUniformlyRecurrent {α : Type*} (y : ℕ → α) : Prop :=
  ∀ M : ℕ, ∃ K : ℕ, ∀ n : ℕ, ∃ j ≤ K, AgreesUpTo M (shiftSeq (n + j) y) y

/-- Uniform recurrence is preserved under left shifts `shiftSeq k`. -/
theorem IsUniformlyRecurrent.shiftSeq {α : Type*} {y : ℕ → α}
    (hy : IsUniformlyRecurrent y) (k : ℕ) :
    IsUniformlyRecurrent (SymbolicSubshift.shiftSeq k y) := by
  intro M
  obtain ⟨K, hK⟩ := hy (k + M)
  refine ⟨K, fun n ↦ ?_⟩
  obtain ⟨j, hjK, hj⟩ := hK n
  have hsh := hj.shiftSeq
  have heq : SymbolicSubshift.shiftSeq k (SymbolicSubshift.shiftSeq (n + j) y) =
      SymbolicSubshift.shiftSeq (n + j) (SymbolicSubshift.shiftSeq k y) := by
    rw [shiftSeq_add, shiftSeq_add, Nat.add_comm]
  rw [heq] at hsh
  exact ⟨j, hjK, hsh⟩

private lemma shiftSeq_mul_period {α : Type*} {y : ℕ → α} {p : ℕ}
    (hper : ∀ n : ℕ, y (n + p) = y n) (q : ℕ) : shiftSeq (p * q) y = y := by
  induction q with
  | zero => exact (congrArg (fun t ↦ shiftSeq t y) (Nat.mul_zero p)).trans (shiftSeq_zero y)
  | succ q ih =>
    refine funext fun m ↦ (congrArg y ?_).trans ((hper (p * q + m)).trans (congrFun ih m))
    rw [Nat.mul_succ]
    omega

/-- Every periodic sequence `y : ℕ → α` of positive period `p ≥ 1` is uniformly recurrent. -/
theorem isUniformlyRecurrent_of_periodic {α : Type*} {y : ℕ → α} {p : ℕ}
    (hp : 1 ≤ p) (hper : ∀ n : ℕ, y (n + p) = y n) : IsUniformlyRecurrent y := by
  refine fun M ↦ ⟨p, fun n ↦ ?_⟩
  let j : ℕ := (p - n % p) % p
  have hmod : n % p < p := Nat.mod_lt n hp
  have hdvd : p ∣ n + j := by
    by_cases h0 : n % p = 0
    · have hj0 : j = 0 := by simp only [j, h0, Nat.sub_zero, Nat.mod_self]
      rw [hj0, Nat.add_zero]
      exact Nat.dvd_of_mod_eq_zero h0
    · have hj_eq : j = p - n % p := Nat.mod_eq_of_lt (by omega)
      have hdiv := Nat.div_add_mod n p
      refine ⟨n / p + 1, ?_⟩
      rw [Nat.mul_succ]
      omega
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨j, Nat.le_of_lt (Nat.mod_lt _ hp), ?_⟩
  rw [hq, shiftSeq_mul_period hper q]
  exact agreesUpTo_refl M y

/-- Two sequences `x, y : ℕ → α` are **proximal** if they agree on arbitrarily long prefixes after
simultaneous left shifts. -/
def AreProximal {α : Type*} (x y : ℕ → α) : Prop :=
  ∀ L : ℕ, ∃ n : ℕ, AgreesUpTo L (shiftSeq n x) (shiftSeq n y)

/-- Symbolic proximality is reflexive on `ℕ → α`. -/
theorem areProximal_refl {α : Type*} (x : ℕ → α) : AreProximal x x :=
  fun L ↦ ⟨0, agreesUpTo_refl L (shiftSeq 0 x)⟩

/-- Symbolic proximality is symmetric on `ℕ → α`. -/
theorem AreProximal.symm {α : Type*} {x y : ℕ → α} (h : AreProximal x y) : AreProximal y x :=
  fun L ↦ Exists.elim (h L) fun n hn ↦ ⟨n, hn.symm⟩

/-- Symbolic proximality is preserved under simultaneous left shifts `shiftSeq k`. -/
theorem AreProximal.shiftSeq {α : Type*} {x y : ℕ → α} (h : AreProximal x y) (k : ℕ) :
    AreProximal (SymbolicSubshift.shiftSeq k x) (SymbolicSubshift.shiftSeq k y) := by
  intro L
  obtain ⟨n, hn⟩ := h (k + L)
  have hsh := hn.shiftSeq
  rw [shiftSeq_add, shiftSeq_add, Nat.add_comm k n, ← shiftSeq_add, ← shiftSeq_add] at hsh
  exact ⟨n, hsh⟩

/-- Symbolic proximality is equivalent to prefix agreement at arbitrarily large shift indices
`n > B` for every bound `B` and prefix length `L`. -/
theorem areProximal_iff_forall_gt {α : Type*} {x y : ℕ → α} :
    AreProximal x y ↔ ∀ B L : ℕ, ∃ n > B, AgreesUpTo L (shiftSeq n x) (shiftSeq n y) := by
  constructor
  · intro h B L
    by_contra hno
    push Not at hno
    choose idx hidx using fun k : ℕ ↦ h (L + k)
    have hle : ∀ k : ℕ, idx k ≤ B := fun k ↦ by
      by_contra hgt
      exact hno (idx k) (Nat.lt_of_not_ge hgt) ((hidx k).mono (Nat.le_add_right L k))
    let f : ℕ → Fin (B + 1) := fun k ↦ ⟨idx k, Nat.lt_succ_of_le (hle k)⟩
    obtain ⟨b, hb_inf⟩ := Finite.exists_infinite_fiber f
    have hb_set : (f ⁻¹' {b}).Infinite := Set.infinite_coe_iff.mp hb_inf
    have htail : shiftSeq b.1 x = shiftSeq b.1 y := by
      funext m
      have hex_gt : ∃ k ∈ f ⁻¹' {b}, m < k := by
        by_contra hbdd
        push Not at hbdd
        exact hb_set ((Set.finite_Iic m).subset fun k hk ↦ hbdd k hk)
      obtain ⟨k, hk_mem, hk_gt⟩ := hex_gt
      have hfk : idx k = b.1 := congrArg Fin.val (Set.mem_preimage.mp hk_mem)
      exact (hfk ▸ hidx k) m (by omega)
    let n₁ : ℕ := B + b.1 + 1
    have hshx : shiftSeq n₁ x = shiftSeq (B + 1) (shiftSeq b.1 x) := by
      rw [shiftSeq_add]
      exact congrArg (fun t ↦ shiftSeq t x) (by omega)
    have hshy : shiftSeq n₁ y = shiftSeq (B + 1) (shiftSeq b.1 y) := by
      rw [shiftSeq_add]
      exact congrArg (fun t ↦ shiftSeq t y) (by omega)
    have heq : shiftSeq n₁ x = shiftSeq n₁ y := by rw [hshx, htail, ← hshy]
    exact hno n₁ (by omega) (heq ▸ agreesUpTo_refl L (shiftSeq n₁ x))
  · intro h L
    obtain ⟨n, _, hn⟩ := h 0 L
    exact ⟨n, hn⟩

/-- Sequence `c` and sequence `y` have **joint return times** if for every bound `B` and prefix
length `M` there exists `n > B` at which both `shiftSeq n c` and `shiftSeq n y` agree with `y` on
their initial `M` coordinates. -/
def HasJointReturn {α : Type*} (c y : ℕ → α) : Prop :=
  ∀ B M : ℕ, ∃ n : ℕ, B < n ∧ AgreesUpTo M (shiftSeq n c) y ∧ AgreesUpTo M (shiftSeq n y) y

/-- Joint return of `c` and `y` implies that `c` and `y` are proximal. -/
theorem HasJointReturn.areProximal {α : Type*} {c y : ℕ → α} (h : HasJointReturn c y) :
    AreProximal c y := by
  intro L
  obtain ⟨n, _, hc, hy⟩ := h 0 L
  exact ⟨n, hc.trans hy.symm⟩

/-- **Symbolic Joint-Return Theorem**: if `y` is uniformly recurrent and `c` is proximal to `y`,
then `c` and `y` possess arbitrarily large joint return times. -/
theorem hasJointReturn_of_uniformlyRecurrent_of_proximal {α : Type*} {c y : ℕ → α}
    (hy : IsUniformlyRecurrent y) (hprox : AreProximal c y) : HasJointReturn c y := by
  intro B M
  obtain ⟨K, hK⟩ := hy M
  obtain ⟨n₀, hn₀⟩ := hprox (B + 1 + K + M)
  obtain ⟨j, hjK, hj⟩ := hK (n₀ + B + 1)
  refine ⟨n₀ + B + 1 + j, by omega, fun m hm ↦ ?_, hj⟩
  have hstep := hn₀ (B + 1 + j + m) (by omega)
  have hidx : n₀ + (B + 1 + j + m) = (n₀ + B + 1 + j) + m := by omega
  dsimp only [shiftSeq] at hstep
  rw [hidx] at hstep
  exact hstep.trans (hj m hm)

/-! ### 2. Classical Auslander–Ellis joint-return theorem on finite palettes -/

@[instance_reducible]
private def finShiftAddAction (r : ℕ) : AddAction ℕ (ℕ → Fin r) where
  vadd := shiftSeq
  zero_vadd := shiftSeq_zero
  add_vadd j k x := (shiftSeq_add j k x).symm

private lemma isOpen_agreesUpTo_fin {r : ℕ} (M : ℕ) (y : ℕ → Fin r) :
    IsOpen {z : ℕ → Fin r | AgreesUpTo M z y} := by
  have heq : {z : ℕ → Fin r | AgreesUpTo M z y} =
      ⋂ m ∈ Finset.range M, (fun z : ℕ → Fin r ↦ z m) ⁻¹' {y m} := by
    ext z
    simp only [Set.mem_ofPred, AgreesUpTo, Set.mem_iInter, Finset.mem_range,
      Set.mem_preimage, Set.mem_singleton_iff]
  rw [heq]
  exact (Finset.finite_toSet (Finset.range M)).isOpen_biInter fun m _ ↦
    (isOpen_discrete ({y m} : Set (Fin r))).preimage (continuous_apply m)

private lemma exists_uniformlyRecurrent_proximal_succ (d : ℕ) (c : ℕ → Fin (d + 1)) :
    ∃ y : ℕ → Fin (d + 1), IsUniformlyRecurrent y ∧ AreProximal c y := by
  let uSeq : UniformSpace (ℕ → Fin (d + 1)) :=
    @Pi.uniformSpace ℕ (fun _ ↦ Fin (d + 1)) (fun _ ↦ ⊥)
  let aSeq : AddAction ℕ (ℕ → Fin (d + 1)) := finShiftAddAction (d + 1)
  have hcont : @ContinuousConstVAdd ℕ (ℕ → Fin (d + 1)) inferInstance aSeq.toVAdd :=
    ⟨fun k ↦ continuous_pi fun n ↦ continuous_apply (k + n)⟩
  obtain ⟨y, _, hap, hprox⟩ :=
    @AddAction.auslander_ellis ℕ (ℕ → Fin (d + 1)) inferInstance uSeq inferInstance inferInstance
      aSeq hcont c
  refine ⟨y, ?_, ?_⟩
  · intro M
    let U : Set (ℕ → Fin (d + 1)) := {z | AgreesUpTo M z y}
    have hU_nhds : U ∈ 𝓝 y := (isOpen_agreesUpTo_fin M y).mem_nhds (agreesUpTo_refl M y)
    have hsyn := (@AddAction.isAlmostPeriodicPt_iff ℕ (ℕ → Fin (d + 1)) inferInstance
      inferInstance aSeq.toVAdd y).mp hap U hU_nhds
    obtain ⟨F, hF⟩ := Set.isAddSyndeticSet_iff.mp hsyn
    refine ⟨F.sup id, fun n ↦ ?_⟩
    obtain ⟨j, hjF, hjn⟩ := hF n
    have hmem : shiftSeq (j + n) y ∈ U := hjn
    have hcomm : shiftSeq (j + n) y = shiftSeq (n + j) y :=
      congrArg (fun t ↦ shiftSeq t y) (Nat.add_comm j n)
    rw [hcomm] at hmem
    exact ⟨j, Finset.le_sup (f := id) hjF, hmem⟩
  · intro L
    let V : Set ((ℕ → Fin (d + 1)) × (ℕ → Fin (d + 1))) := {p | AgreesUpTo L p.1 p.2}
    have hV_unif : V ∈ @uniformity (ℕ → Fin (d + 1)) uSeq := by
      rw [@Pi.uniformity ℕ (fun _ ↦ Fin (d + 1)) (fun _ ↦ ⊥)]
      refine Filter.mem_of_superset
        ((Filter.biInter_finset_mem (Finset.range L)).mpr fun m _ ↦
          Filter.mem_iInf_of_mem m (Filter.preimage_mem_comap
            (@DiscreteUniformity.relId_mem_uniformity (Fin (d + 1)) ⊥ inferInstance)))
        fun p hp m hm ↦ Set.mem_iInter₂.mp hp m (Finset.mem_range.mpr hm)
    exact (@AddAction.proximal_iff ℕ (ℕ → Fin (d + 1)) uSeq aSeq.toVAdd c y).mp hprox V hV_unif

/-- **Symbolic Auslander–Ellis Theorem on Finite Palettes**: for every positive palette size
`1 ≤ r` and every coloring `c : ℕ → Fin r`, there exists a sequence `y : ℕ → Fin r` that is both
uniformly recurrent and proximal to `c`. -/
theorem exists_uniformlyRecurrent_proximal_fin {r : ℕ} (hr : 1 ≤ r) (c : ℕ → Fin r) :
    ∃ y : ℕ → Fin r, IsUniformlyRecurrent y ∧ AreProximal c y := by
  have heq : r - 1 + 1 = r := Nat.sub_add_cancel hr
  obtain ⟨y', hy'_ur, hy'_pr⟩ :=
    exists_uniformlyRecurrent_proximal_succ (r - 1) (fun n ↦ Fin.cast heq.symm (c n))
  refine ⟨fun n ↦ Fin.cast heq (y' n), fun M ↦ ?_, fun L ↦ ?_⟩
  · obtain ⟨K, hK⟩ := hy'_ur M
    refine ⟨K, fun n ↦ ?_⟩
    obtain ⟨j, hjK, hj⟩ := hK n
    exact ⟨j, hjK, fun m hm ↦ congrArg (Fin.cast heq) (hj m hm)⟩
  · obtain ⟨n, hn⟩ := hy'_pr L
    exact ⟨n, fun m hm ↦ Fin.ext (congrArg (fun z : Fin (r - 1 + 1) ↦ z.1) (hn m hm))⟩

/-- **Finite-Palette Joint-Return Theorem**: for `1 ≤ r` and `c : ℕ → Fin r`, there exists
`y : ℕ → Fin r` satisfying `HasJointReturn c y`. -/
theorem exists_hasJointReturn_fin {r : ℕ} (hr : 1 ≤ r) (c : ℕ → Fin r) :
    ∃ y : ℕ → Fin r, HasJointReturn c y := by
  obtain ⟨y, hy, hprox⟩ := exists_uniformlyRecurrent_proximal_fin hr c
  exact ⟨y, hasJointReturn_of_uniformlyRecurrent_of_proximal hy hprox⟩

/-! ### 3. Effective minimal subshift construction in three Turing jumps -/

/-- The finite factor of length `m` starting at index `n` in `x : ℕ → α`. -/
def wordAt {α : Type*} (x : ℕ → α) (n m : ℕ) : List α := (List.range m).map (fun i ↦ x (n + i))

/-- The extracted factor `wordAt x n m` has length `m`. -/
@[scoped simp] theorem length_wordAt {α : Type*} (x : ℕ → α) (n m : ℕ) :
    (wordAt x n m).length = m := by simp only [wordAt, List.length_map, List.length_range]

private lemma getElem_wordAt {α : Type*} (x : ℕ → α) (n m i : ℕ) (hi : i < (wordAt x n m).length) :
    (wordAt x n m)[i] = x (n + i) := by simp only [wordAt, List.getElem_map, List.getElem_range]

private lemma wordAt_shiftSeq {α : Type*} (x : ℕ → α) (d k m : ℕ) :
    wordAt (shiftSeq d x) k m = wordAt x (d + k) m := by
  refine List.ext_getElem (by simp only [length_wordAt]) fun i hi₁ hi₂ ↦ ?_
  rw [getElem_wordAt, getElem_wordAt, shiftSeq_apply]
  exact congrArg x (by omega)

private lemma drop_take_wordAt {α : Type*} (x : ℕ → α) {N k m : ℕ} (hkm : k + m ≤ N) :
    ((wordAt x 0 N).drop k).take m = wordAt x k m := by
  have hlen : (((wordAt x 0 N).drop k).take m).length = (wordAt x k m).length := by
    simp only [List.length_take, List.length_drop, length_wordAt]
    omega
  refine List.ext_getElem hlen fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_take, List.getElem_drop, getElem_wordAt, getElem_wordAt]
  exact congrArg x (by omega)

/-- Membership of `y` in the `ω`-limit set of `c` via arbitrarily large shifts agreeing with `y`. -/
def MemOmegaLimit {α : Type*} (c y : ℕ → α) : Prop :=
  ∀ B L : ℕ, ∃ n > B, AgreesUpTo L (shiftSeq n c) y

/-- Joint return between `c` and `y` implies that `y` belongs to the `ω`-limit set of `c`. -/
theorem HasJointReturn.memOmegaLimit {α : Type*} {c y : ℕ → α} (h : HasJointReturn c y) :
    MemOmegaLimit c y := fun B L ↦ Exists.elim (h B L) fun n ⟨hnB, hc, _⟩ ↦ ⟨n, hnB, hc⟩

/-- Paired function-graph oracle `Set.funGraph (fun n ↦ (c n).1)` of `c : ℕ → Fin r`. -/
def cGraph {r : ℕ} (c : ℕ → Fin r) : Set ℕ := Set.funGraph fun n ↦ (c n).1

/-- A finite word `w : List (Fin r)` occurs at arbitrarily large positions in `c : ℕ → Fin r`. -/
def OccursInfinitelyOften {r : ℕ} (c : ℕ → Fin r) (w : List (Fin r)) : Prop :=
  ∀ B : ℕ, ∃ n > B, ∀ i : Fin w.length, c (n + i.1) = w.get i

private lemma occursInfinitelyOften_iff_wordAt {r : ℕ} {c : ℕ → Fin r} {w : List (Fin r)} :
    OccursInfinitelyOften c w ↔ ∀ B : ℕ, ∃ n > B, wordAt c n w.length = w := by
  refine forall_congr' fun B ↦ exists_congr fun n ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, ?_⟩
  · refine List.ext_getElem (length_wordAt c n w.length) fun i hi₁ hi₂ ↦ ?_
    rw [getElem_wordAt]
    exact h ⟨i, hi₂⟩
  · intro h i
    have hi₁ : i.1 < (wordAt c n w.length).length := (length_wordAt c n w.length).symm ▸ i.2
    have hget := congrArg (fun l : List (Fin r) ↦ l[i.1]?) h
    rwa [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem i.2, Option.some.injEq,
      getElem_wordAt] at hget

/-- `y : ℕ → Fin r` lies in the `ω`-limit set of `c` iff every `wordAt y k m` occurs infinitely
often in `c`. -/
theorem memOmegaLimit_iff_forall_occursInfinitelyOften {r : ℕ} {c y : ℕ → Fin r} :
    MemOmegaLimit c y ↔ ∀ k m : ℕ, OccursInfinitelyOften c (wordAt y k m) := by
  constructor
  · intro h k m
    rw [occursInfinitelyOften_iff_wordAt, length_wordAt]
    intro B
    obtain ⟨n, hnB, hag⟩ := h B (k + m)
    refine ⟨n + k, by omega, List.ext_getElem (by simp only [length_wordAt]) fun i hi₁ hi₂ ↦ ?_⟩
    rw [getElem_wordAt, getElem_wordAt]
    have him : i < m := by simpa only [length_wordAt] using hi₂
    have hstep := hag (k + i) (by omega)
    dsimp only [shiftSeq] at hstep
    rwa [show n + (k + i) = n + k + i by omega] at hstep
  · intro h B L
    have h0 := occursInfinitelyOften_iff_wordAt.mp (h 0 L) B
    rw [length_wordAt] at h0
    obtain ⟨n, hnB, hw⟩ := h0
    refine ⟨n, hnB, fun m hm ↦ ?_⟩
    have hm₁ : m < (wordAt c n L).length := by simpa only [length_wordAt] using hm
    have hm₂ : m < (wordAt y 0 L).length := by simpa only [length_wordAt] using hm
    have hget := congrArg (fun l : List (Fin r) ↦ l[m]?) hw
    rwa [List.getElem?_eq_getElem hm₁, List.getElem?_eq_getElem hm₂, Option.some.injEq,
      getElem_wordAt, getElem_wordAt, Nat.zero_add] at hget

/-- Canonical `ℕ` code `Encodable.encode (w.map Fin.val)` of a finite word `w : List (Fin r)`. -/
def encodeWord {r : ℕ} (w : List (Fin r)) : ℕ := Encodable.encode (w.map Fin.val)

private lemma encodeWord_injective (r : ℕ) : Function.Injective (encodeWord (r := r)) :=
  fun _ _ h ↦ (List.map_injective_iff.mpr fun _ _ hv ↦ Fin.ext hv) (Encodable.encode_injective h)

/-- Set of codes `encodeWord w` of finite words `w : List (Fin r)` occurring infinitely often in
`c`. -/
def occursInfOftenCodes {r : ℕ} (c : ℕ → Fin r) : Set ℕ :=
  {k : ℕ | ∃ w : List (Fin r), encodeWord w = k ∧ OccursInfinitelyOften c w}

/-- `encodeWord w` belongs to `occursInfOftenCodes c` iff `w` occurs infinitely often in `c`. -/
@[scoped simp] theorem encodeWord_mem_occursInfOftenCodes {r : ℕ} (c : ℕ → Fin r)
    (w : List (Fin r)) :
    encodeWord w ∈ occursInfOftenCodes c ↔ OccursInfinitelyOften c w :=
  ⟨fun ⟨_, hw', hocc⟩ ↦ (encodeWord_injective r hw').symm ▸ hocc, fun hocc ↦ ⟨w, rfl, hocc⟩⟩

private lemma mem_occursInfOftenCodes_iff_ofNat {r : ℕ} (c : ℕ → Fin r) (k : ℕ) :
    k ∈ occursInfOftenCodes c ↔
      ∀ B : ℕ, ∃ n > B,
        wordAt (fun i ↦ (c i).1) n (Denumerable.ofNat (List ℕ) k).length =
          Denumerable.ofNat (List ℕ) k := by
  let l : List ℕ := Denumerable.ofNat (List ℕ) k
  have hmap : ∀ n m : ℕ, (wordAt c n m).map Fin.val = wordAt (fun i ↦ (c i).1) n m := fun _ _ ↦ by
    simp only [wordAt, List.map_map, Function.comp_def]
  constructor
  · rintro ⟨w, rfl, hocc⟩ B
    rw [show Denumerable.ofNat (List ℕ) (encodeWord w) = w.map Fin.val from
      Denumerable.ofNat_encode (w.map Fin.val), List.length_map]
    obtain ⟨n, hnB, hw⟩ := occursInfinitelyOften_iff_wordAt.mp hocc B
    exact ⟨n, hnB, (hmap n w.length).symm.trans (congrArg (List.map Fin.val) hw)⟩
  · intro hall
    obtain ⟨n₀, _, hn₀⟩ := hall 0
    let w : List (Fin r) := wordAt c n₀ l.length
    have hw_val : w.map Fin.val = l := (hmap n₀ l.length).trans hn₀
    have hw_code : encodeWord w = k := by
      dsimp only [encodeWord]
      rw [hw_val]
      exact Denumerable.encode_ofNat k
    refine ⟨w, hw_code, occursInfinitelyOften_iff_wordAt.mpr fun B ↦ ?_⟩
    obtain ⟨n, hnB, hn⟩ := hall B
    refine ⟨n, hnB, List.map_injective_iff.mpr (fun _ _ hv ↦ Fin.ext hv) ?_⟩
    rw [length_wordAt c n₀ l.length, hmap, hn, hw_val]

/-- **Two-Jump Complexity of Infinitely-Occurring Words**: for every finite coloring
`c : ℕ → Fin r`, the code set `occursInfOftenCodes c` is Turing reducible to `(cGraph c).jump.jump`.
-/
theorem turingReducible_occursInfOftenCodes_jump_jump {r : ℕ} (c : ℕ → Fin r) :
    (occursInfOftenCodes c).oracle ≤ᵀ (cGraph c).jump.jump.oracle := by
  have hc_val : ComputableIn {(cGraph c).oracle} (fun i : ℕ ↦ (c i).1) :=
    Set.turingReducible_oracle_funGraph (fun i ↦ (c i).1)
  have hword_nat : ComputableIn₂ {(cGraph c).oracle} (wordAt (fun i ↦ (c i).1)) :=
    ComputableIn₂.list_range_map (hc_val.comp Primrec.nat_add.computableIn)
  have hlen_ofNat : Primrec (fun k : ℕ ↦ (Denumerable.ofNat (List ℕ) k).length) :=
    Primrec.list_length.comp (Primrec.ofNat (List ℕ))
  have hw_code : ComputableIn {(cGraph c).oracle}
      (fun q : (ℕ × ℕ) × ℕ ↦
        Encodable.encode
          (wordAt (fun i ↦ (c i).1) q.2 (Denumerable.ofNat (List ℕ) q.1.1).length)) :=
    Primrec.encode.computableIn.comp
      (hword_nat.comp
        (ComputableIn.snd.pair
          (hlen_ofNat.computableIn.comp (ComputableIn.fst.comp ComputableIn.fst))))
  have heq_code : ComputableIn {(cGraph c).oracle}
      (fun q : (ℕ × ℕ) × ℕ ↦
        decide (Encodable.encode
          (wordAt (fun i ↦ (c i).1) q.2 (Denumerable.ofNat (List ℕ) q.1.1).length) = q.1.1)) :=
    (Primrec.eq.comp Primrec.fst Primrec.snd).decide.computableIn.comp
      (hw_code.pair (ComputableIn.fst.comp ComputableIn.fst))
  have hlt_b : ComputableIn {(cGraph c).oracle} (fun q : (ℕ × ℕ) × ℕ ↦ decide (q.1.2 < q.2)) :=
    (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).decide.computableIn
  have hmat := Primrec.and.computableIn.comp (hlt_b.pair heq_code)
  have hsig : IsSigma (cGraph c) 1
      (fun p : ℕ × ℕ ↦ ∃ n : ℕ, p.2 < n ∧
        wordAt (fun i ↦ (c i).1) n (Denumerable.ofNat (List ℕ) p.1).length =
          Denumerable.ofNat (List ℕ) p.1) := by
    refine isSigma_one_iff.2 ⟨_, hmat, fun p ↦ exists_congr fun n ↦ ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact and_congr_right fun _ ↦
      ⟨fun h ↦ (congrArg Encodable.encode h).trans (Denumerable.encode_ofNat p.1),
        fun h ↦ (Denumerable.ofNat_encode
          (wordAt (fun i ↦ (c i).1) n (Denumerable.ofNat (List ℕ) p.1).length)).symm.trans
          (congrArg (Denumerable.ofNat (List ℕ)) h)⟩
  have hpi : IsPi (cGraph c) 2 (· ∈ occursInfOftenCodes c) :=
    (isPi_succ_iff.2 ⟨_, hsig, fun _ ↦ Iff.rfl⟩).of_eq fun k ↦
      (mem_occursInfOftenCodes_iff_ofNat c k).symm
  exact isDelta_succ_mem_iff_turingReducible_iterate_jump.1 hpi.delta_succ

/-- Every contiguous factor `(u.drop k).take m` (with `k + m ≤ u.length`) of `u` satisfies `P`. -/
def AllFactors {α : Type*} (P : List α → Prop) (u : List α) : Prop :=
  ∀ k m : ℕ, k + m ≤ u.length → P ((u.drop k).take m)

/-- Every predicate `P` holds on all contiguous factors of `[]` iff `P []` holds. -/
theorem allFactors_nil {α : Type*} (P : List α → Prop) : AllFactors P [] ↔ P [] :=
  ⟨fun h ↦ h 0 0 (Nat.zero_le 0), fun hp k m hkm ↦ by
    have hlen : k + m ≤ 0 := hkm
    have hk0 : k = 0 := by omega
    have hm0 : m = 0 := by omega
    subst hk0
    subst hm0
    exact hp⟩

/-- The tautological word predicate `fun _ ↦ True` holds across all factors of every word `u`. -/
theorem allFactors_true {α : Type*} (u : List α) : AllFactors (fun _ ↦ True) u :=
  fun _ _ _ ↦ trivial

/-- Extension of a finite word `u : Fin m → Fin r` (`1 ≤ r`) to `ℕ → Fin r` by padding with
`⟨0, hr⟩`. -/
def padWord {r m : ℕ} (hr : 1 ≤ r) (u : Fin m → Fin r) : ℕ → Fin r :=
  fun i ↦ if hi : i < m then u ⟨i, hi⟩ else ⟨0, hr⟩

/-- On indices `i < m`, `padWord hr u i` evaluates to `u ⟨i, hi⟩`. -/
theorem padWord_lt {r m : ℕ} (hr : 1 ≤ r) (u : Fin m → Fin r) {i : ℕ} (hi : i < m) :
    padWord hr u i = u ⟨i, hi⟩ := by
  simp only [padWord, hi, ↓reduceDIte]

/-- Existence of finite admissible words of every length `m` avoiding a finite list `F` of
forbidden factors and using only factors that occur infinitely often in `c`. -/
def HasAdmissiblePrefix {r : ℕ} (hr : 1 ≤ r) (c : ℕ → Fin r) (F : List (List (Fin r))) : Prop :=
  ∀ m : ℕ, ∃ u : Fin m → Fin r,
    AllFactors (fun v ↦ OccursInfinitelyOften c v ∧ v ∉ F) (wordAt (padWord hr u) 0 m)

/-- Partial conversion of a list of natural numbers into `List (Fin r)` when every entry is
strictly below `r`. -/
def listNatToFin (r : ℕ) : List ℕ → Option (List (Fin r))
  | [] => some []
  | a :: l => if ha : a < r then (listNatToFin r l).map (⟨a, ha⟩ :: ·) else none

/-- Decoding the natural-number value list `w.map Fin.val` via `listNatToFin r` recovers
`some w`. -/
theorem listNatToFin_map_val {r : ℕ} (w : List (Fin r)) :
    listNatToFin r (w.map Fin.val) = some w := by
  induction w with
  | nil => rfl
  | cons a u ih =>
    simp only [List.map_cons, listNatToFin, a.2, ↓reduceDIte, ih, Option.map_some]

private lemma map_val_of_listNatToFin_eq_some {r : ℕ} {l : List ℕ} {w : List (Fin r)}
    (h : listNatToFin r l = some w) : w.map Fin.val = l := by
  induction l generalizing w with
  | nil =>
    simp only [listNatToFin, Option.some.injEq] at h
    subst h
    rfl
  | cons a t ih =>
    dsimp only [listNatToFin] at h
    split_ifs at h with ha
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [List.map_cons, ih hu]

private lemma listNatToFin_isSome_iff {r : ℕ} (l : List ℕ) :
    (listNatToFin r l).isSome = l.all (fun a ↦ decide (a < r)) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    dsimp only [listNatToFin]
    by_cases ha : a < r
    · simp only [ha, ↓reduceDIte, Option.isSome_map, List.all_cons, decide_true, Bool.true_and, ih]
    · simp only [ha, ↓reduceDIte, Option.isSome_none, List.all_cons, decide_false, Bool.false_and]

/-- Stagewise greedy enumeration of forbidden words over `ℕ`: stage `s` decodes `ofNat (List ℕ) s`
via `listNatToFin r` and adds `w` whenever `HasAdmissiblePrefix hr c (w :: prev)` holds. -/
noncomputable def forbiddenWordsAt {r : ℕ} (hr : 1 ≤ r) (c : ℕ → Fin r) :
    ℕ → List (List (Fin r))
  | 0 => []
  | s + 1 =>
    match listNatToFin r (Denumerable.ofNat (List ℕ) s) with
    | none => forbiddenWordsAt hr c s
    | some w =>
      @ite _ (HasAdmissiblePrefix hr c (w :: forbiddenWordsAt hr c s))
        (Classical.propDecidable _) (w :: forbiddenWordsAt hr c s) (forbiddenWordsAt hr c s)

/-- The canonical minimal subshift inside the `ω`-limit set of `c` (`1 ≤ r`), cut out by avoiding
all stagewise forbidden words `forbiddenWordsAt hr c s`. -/
def minimalLimitSubshift {r : ℕ} (hr : 1 ≤ r) (c : ℕ → Fin r) : Set (ℕ → Fin r) :=
  {y : ℕ → Fin r | MemOmegaLimit c y ∧
    ∀ s : ℕ, ∀ w ∈ forbiddenWordsAt hr c s, ∀ k : ℕ, wordAt y k w.length ≠ w}

private def stageSubshift {r : ℕ} (c : ℕ → Fin r) (F : List (List (Fin r))) : Set (ℕ → Fin r) :=
  {y : ℕ → Fin r | MemOmegaLimit c y ∧ ∀ w ∈ F, ∀ k : ℕ, wordAt y k w.length ≠ w}

private lemma isClosed_wordAt_pred {r : ℕ} (P : List (Fin r) → Prop) (k m : ℕ) :
    IsClosed {y : ℕ → Fin r | P (wordAt y k m)} := by
  let proj : (ℕ → Fin r) → (Fin m → Fin r) := fun y i ↦ y (k + i.1)
  have hcont : Continuous proj := continuous_pi fun i ↦ continuous_apply (k + i.1)
  have heq : {y : ℕ → Fin r | P (wordAt y k m)} = proj ⁻¹' {u | P (List.ofFn u)} := by
    ext y
    suffices wordAt y k m = List.ofFn (proj y) by
      simp only [Set.mem_ofPred, Set.mem_preimage, this]
    refine List.ext_getElem (by simp only [length_wordAt, List.length_ofFn]) fun i hi₁ hi₂ ↦ ?_
    rw [getElem_wordAt, List.getElem_ofFn]
  rw [heq]
  exact (isClosed_discrete {u | P (List.ofFn u)}).preimage hcont

private lemma isClosed_stageSubshift {r : ℕ} (c : ℕ → Fin r) (F : List (List (Fin r))) :
    IsClosed (stageSubshift c F) := by
  have heq : stageSubshift c F =
      (⋂ p : ℕ × ℕ, {y : ℕ → Fin r | OccursInfinitelyOften c (wordAt y p.1 p.2)}) ∩
        ⋂ w : List (Fin r), ⋂ (_ : w ∈ F), ⋂ k : ℕ, {y : ℕ → Fin r | wordAt y k w.length ≠ w} := by
    ext y
    simp only [stageSubshift, Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter, Prod.forall,
      memOmegaLimit_iff_forall_occursInfinitelyOften]
  rw [heq]
  exact IsClosed.inter
    (isClosed_iInter fun p ↦ isClosed_wordAt_pred (OccursInfinitelyOften c) p.1 p.2)
    (isClosed_iInter fun w ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun k ↦
      isClosed_wordAt_pred (fun v ↦ v ≠ w) k w.length)

private lemma hasAdmissiblePrefix_iff_stageSubshift_nonempty {r : ℕ} (hr : 1 ≤ r)
    (c : ℕ → Fin r) (F : List (List (Fin r))) :
    HasAdmissiblePrefix hr c F ↔ (stageSubshift c F).Nonempty := by
  let P : List (Fin r) → Prop := fun v ↦ OccursInfinitelyOften c v ∧ v ∉ F
  have hstage_eq : stageSubshift c F = {y : ℕ → Fin r | ∀ k m : ℕ, P (wordAt y k m)} := by
    ext y
    simp only [stageSubshift, Set.mem_ofPred, memOmegaLimit_iff_forall_occursInfinitelyOften, P]
    refine ⟨fun ⟨hocc, hav⟩ k m ↦ ⟨hocc k m, fun hmem ↦
      hav (wordAt y k m) hmem k (by rw [length_wordAt])⟩,
      fun h ↦ ⟨fun k m ↦ (h k m).1, fun w hw k heq ↦ (heq ▸ (h k w.length).2) hw⟩⟩
  rw [hstage_eq]
  constructor
  · intro hadm
    let C : ℕ × ℕ → Set (ℕ → Fin r) := fun p ↦ {y : ℕ → Fin r | P (wordAt y p.1 p.2)}
    have hfip : ∀ s : Finset (ℕ × ℕ), (Set.univ ∩ ⋂ p ∈ s, C p).Nonempty := fun s ↦ by
      let M : ℕ := s.sup (fun p ↦ p.1 + p.2)
      obtain ⟨u, hu⟩ := hadm M
      refine ⟨padWord hr u, Set.mem_univ _, Set.mem_iInter₂.mpr fun p hp ↦ ?_⟩
      have hle : p.1 + p.2 ≤ M := Finset.le_sup (f := fun q : ℕ × ℕ ↦ q.1 + q.2) hp
      have hfactor := hu p.1 p.2 ((length_wordAt (padWord hr u) 0 M).symm ▸ hle)
      rwa [drop_take_wordAt (padWord hr u) hle] at hfactor
    obtain ⟨y, _, hy⟩ :=
      isCompact_univ.inter_iInter_nonempty C (fun p ↦ isClosed_wordAt_pred P p.1 p.2) hfip
    exact ⟨y, fun k m ↦ Set.mem_iInter.mp hy (k, m)⟩
  · rintro ⟨y, hy⟩ m
    let u : Fin m → Fin r := fun i ↦ y i.1
    refine ⟨u, fun k d hkd ↦ ?_⟩
    rw [length_wordAt] at hkd
    have hpre : wordAt (padWord hr u) 0 m = wordAt y 0 m := by
      refine List.ext_getElem (by simp only [length_wordAt]) fun i hi₁ hi₂ ↦ ?_
      rw [getElem_wordAt, getElem_wordAt]
      have him : i < m := by simpa only [length_wordAt] using hi₂
      simp only [Nat.zero_add, padWord, him, ↓reduceDIte, u]
    rw [hpre, drop_take_wordAt y hkd]
    exact hy k d

/-- With an empty forbidden list `[]`, every finite-palette coloring `c : ℕ → Fin r` (`1 ≤ r`) has
admissible prefixes of all lengths. -/
theorem hasAdmissiblePrefix_nil {r : ℕ} (hr : 1 ≤ r) (c : ℕ → Fin r) :
    HasAdmissiblePrefix hr c [] :=
  (hasAdmissiblePrefix_iff_stageSubshift_nonempty hr c []).mpr
    (Exists.elim (exists_hasJointReturn_fin hr c) fun y hy ↦
      ⟨y, hy.memOmegaLimit, fun _ hw ↦ False.elim (List.not_mem_nil hw)⟩)

/-- The stagewise forbidden-word list `forbiddenWordsAt hr c s` grows monotonically in `s`. -/
theorem subset_forbiddenWordsAt_succ {r : ℕ} (hr : 1 ≤ r) (c : ℕ → Fin r) (s : ℕ) :
    forbiddenWordsAt hr c s ⊆ forbiddenWordsAt hr c (s + 1) := fun v hv ↦ by
  cases hd : listNatToFin r (Denumerable.ofNat (List ℕ) s) with
  | none => simpa only [forbiddenWordsAt, hd] using hv
  | some w =>
    simp only [forbiddenWordsAt, hd]
    split_ifs
    · exact List.mem_cons_of_mem w hv
    · exact hv

private lemma stageSubshift_forbiddenWordsAt_nonempty {r : ℕ} (hr : 1 ≤ r) (c : ℕ → Fin r) :
    ∀ s : ℕ, (stageSubshift c (forbiddenWordsAt hr c s)).Nonempty
  | 0 => Exists.elim (exists_hasJointReturn_fin hr c) fun y hy ↦
      ⟨y, hy.memOmegaLimit, fun _ hw ↦ False.elim (List.not_mem_nil hw)⟩
  | s + 1 => by
    have ih := stageSubshift_forbiddenWordsAt_nonempty hr c s
    cases hd : listNatToFin r (Denumerable.ofNat (List ℕ) s) with
    | none => simpa only [forbiddenWordsAt, hd] using ih
    | some w =>
      simp only [forbiddenWordsAt, hd]
      split_ifs with hadm
      · exact (hasAdmissiblePrefix_iff_stageSubshift_nonempty hr c _).mp hadm
      · exact ih

private lemma minimalLimitSubshift_eq_iInter {r : ℕ} (hr : 1 ≤ r) (c : ℕ → Fin r) :
    minimalLimitSubshift hr c = ⋂ s : ℕ, stageSubshift c (forbiddenWordsAt hr c s) := by
  ext y
  simp only [minimalLimitSubshift, stageSubshift, Set.mem_ofPred, Set.mem_iInter]
  exact ⟨fun ⟨hom, hav⟩ s ↦ ⟨hom, hav s⟩, fun h ↦ ⟨(h 0).1, fun s ↦ (h s).2⟩⟩

/-- For every `1 ≤ r` and `c : ℕ → Fin r`, `minimalLimitSubshift hr c` is nonempty. -/
theorem minimalLimitSubshift_nonempty {r : ℕ} (hr : 1 ≤ r) (c : ℕ → Fin r) :
    (minimalLimitSubshift hr c).Nonempty := by
  rw [minimalLimitSubshift_eq_iInter hr c]
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun s ↦ stageSubshift c (forbiddenWordsAt hr c s))
    (fun s _ hy ↦ ⟨hy.1, fun w hw ↦ hy.2 w (subset_forbiddenWordsAt_succ hr c s hw)⟩)
    (stageSubshift_forbiddenWordsAt_nonempty hr c)
    (isClosed_stageSubshift c (forbiddenWordsAt hr c 0)).isCompact
    (fun s ↦ isClosed_stageSubshift c (forbiddenWordsAt hr c s))

/-- `minimalLimitSubshift hr c` is closed in the product topology on `ℕ → Fin r`. -/
theorem isClosed_minimalLimitSubshift {r : ℕ} (hr : 1 ≤ r) (c : ℕ → Fin r) :
    IsClosed (minimalLimitSubshift hr c) :=
  minimalLimitSubshift_eq_iInter hr c ▸
    isClosed_iInter fun s ↦ isClosed_stageSubshift c (forbiddenWordsAt hr c s)

/-- Every element of `minimalLimitSubshift hr c` belongs to the `ω`-limit set of `c`. -/
theorem minimalLimitSubshift_subset_memOmegaLimit {r : ℕ} (hr : 1 ≤ r) (c : ℕ → Fin r) :
    minimalLimitSubshift hr c ⊆ {y : ℕ → Fin r | MemOmegaLimit c y} := fun _ hy ↦ hy.1

/-- `minimalLimitSubshift hr c` is invariant under `shiftSeq k` for every `k : ℕ`. -/
theorem shiftSeq_mem_minimalLimitSubshift {r : ℕ} (hr : 1 ≤ r) (c : ℕ → Fin r)
    {y : ℕ → Fin r} (hy : y ∈ minimalLimitSubshift hr c) (k : ℕ) :
    shiftSeq k y ∈ minimalLimitSubshift hr c :=
  ⟨memOmegaLimit_iff_forall_occursInfinitelyOften.mpr fun d m ↦
    wordAt_shiftSeq y k d m ▸ (memOmegaLimit_iff_forall_occursInfinitelyOften.mp hy.1) (k + d) m,
    fun s w hw j ↦ wordAt_shiftSeq y k j w.length ▸ hy.2 s w hw (k + j)⟩

private lemma occurs_every_mem_iff_not_mem_forbiddenWordsAt {r : ℕ} (hr : 1 ≤ r)
    (c : ℕ → Fin r) (w : List (Fin r)) :
    (∀ y ∈ minimalLimitSubshift hr c, ∃ k : ℕ, wordAt y k w.length = w) ↔
      w ∉ forbiddenWordsAt hr c (encodeWord w + 1) := by
  constructor
  · intro hall hmem
    obtain ⟨y₀, hy₀⟩ := minimalLimitSubshift_nonempty hr c
    obtain ⟨k, hk⟩ := hall y₀ hy₀
    exact hy₀.2 (encodeWord w + 1) w hmem k hk
  · intro hnot y hy
    by_contra hno
    push Not at hno
    have hstage : y ∈ stageSubshift c (w :: forbiddenWordsAt hr c (encodeWord w)) :=
      ⟨hy.1, fun v hv k ↦ (List.mem_cons.mp hv).elim (fun h ↦ h ▸ hno k)
        (fun hv_old ↦ hy.2 (encodeWord w) v hv_old k)⟩
    have hadm := (hasAdmissiblePrefix_iff_stageSubshift_nonempty hr c _).mpr ⟨y, hstage⟩
    have hdec : listNatToFin r (Denumerable.ofNat (List ℕ) (encodeWord w)) = some w := by
      dsimp only [encodeWord]
      rw [Denumerable.ofNat_encode]
      exact listNatToFin_map_val w
    exact hnot (by simp only [forbiddenWordsAt, hdec, hadm, ↓reduceIte, List.mem_cons, true_or])

private lemma exists_mem_word_iff_not_mem_forbiddenWordsAt {r : ℕ} (hr : 1 ≤ r)
    (c : ℕ → Fin r) (w : List (Fin r)) :
    (∃ y ∈ minimalLimitSubshift hr c, ∃ k : ℕ, wordAt y k w.length = w) ↔
      w ∉ forbiddenWordsAt hr c (encodeWord w + 1) := by
  refine ⟨fun ⟨y, hy, k, hk⟩ hmem ↦ hy.2 (encodeWord w + 1) w hmem k hk, fun hnot ↦ ?_⟩
  obtain ⟨y₀, hy₀⟩ := minimalLimitSubshift_nonempty hr c
  exact ⟨y₀, hy₀, (occurs_every_mem_iff_not_mem_forbiddenWordsAt hr c w).mpr hnot y₀ hy₀⟩

/-- **Minimality of `minimalLimitSubshift`**: every nonempty closed shift-invariant subset
`K ⊆ minimalLimitSubshift hr c` equals `minimalLimitSubshift hr c`. -/
theorem eq_minimalLimitSubshift_of_subset {r : ℕ} (hr : 1 ≤ r) (c : ℕ → Fin r)
    {K : Set (ℕ → Fin r)} (hKsub : K ⊆ minimalLimitSubshift hr c) (hKne : K.Nonempty)
    (hKcl : IsClosed K) (hKinv : ∀ k : ℕ, ∀ z ∈ K, shiftSeq k z ∈ K) :
    K = minimalLimitSubshift hr c := by
  refine Subset.antisymm hKsub fun y hy ↦ ?_
  obtain ⟨z₀, hz₀⟩ := hKne
  rw [← hKcl.closure_eq, mem_closure_iff]
  intro U hUo hyU
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hUo y hyU
  let L : ℕ := I.sup (fun i ↦ i + 1)
  let w : List (Fin r) := wordAt y 0 L
  have hw_not : w ∉ forbiddenWordsAt hr c (encodeWord w + 1) :=
    (exists_mem_word_iff_not_mem_forbiddenWordsAt hr c w).mp ⟨y, hy, 0, by rw [length_wordAt]⟩
  obtain ⟨k, hk⟩ :=
    (occurs_every_mem_iff_not_mem_forbiddenWordsAt hr c w).mpr hw_not z₀ (hKsub hz₀)
  refine ⟨shiftSeq k z₀, hIu fun i hiI ↦ ?_, hKinv k z₀ hz₀⟩
  have hiL : i < L :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (Finset.le_sup (f := fun m : ℕ ↦ m + 1) hiI)
  have hlen_w : w.length = L := length_wordAt y 0 L
  have hi₁ : i < (wordAt z₀ k w.length).length := by simpa only [length_wordAt, hlen_w] using hiL
  have hi₂ : i < w.length := hlen_w ▸ hiL
  have hget := congrArg (fun l : List (Fin r) ↦ l[i]?) hk
  rw [List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂, Option.some.injEq] at hget
  dsimp only [w] at hget
  rw [getElem_wordAt, getElem_wordAt, Nat.zero_add] at hget
  rw [shiftSeq_apply, hget]
  exact (hu i hiI).2

/-- Every sequence `y ∈ minimalLimitSubshift hr c` is uniformly recurrent. -/
theorem isUniformlyRecurrent_of_mem_minimalLimitSubshift {r : ℕ} (hr : 1 ≤ r) (c : ℕ → Fin r)
    {y : ℕ → Fin r} (hy : y ∈ minimalLimitSubshift hr c) : IsUniformlyRecurrent y := by
  intro M
  by_contra hno
  push Not at hno
  let C : ℕ → Set (ℕ → Fin r) := fun j ↦ {z : ℕ → Fin r | wordAt z j M ≠ wordAt y 0 M}
  have hclC : ∀ j : ℕ, IsClosed (C j) := fun j ↦
    isClosed_wordAt_pred (fun v ↦ v ≠ wordAt y 0 M) j M
  have hfip : ∀ F : Finset ℕ, ((minimalLimitSubshift hr c) ∩ ⋂ j ∈ F, C j).Nonempty := fun F ↦ by
    obtain ⟨n, hn⟩ := hno (F.sup id)
    refine ⟨shiftSeq n y, shiftSeq_mem_minimalLimitSubshift hr c hy n,
      Set.mem_iInter₂.mpr fun j hjF heq ↦ hn j (Finset.le_sup (f := id) hjF) fun m hm ↦ ?_⟩
    have hm₁ : m < (wordAt (shiftSeq n y) j M).length := by simpa only [length_wordAt] using hm
    have hm₂ : m < (wordAt y 0 M).length := by simpa only [length_wordAt] using hm
    have hget := congrArg (fun l : List (Fin r) ↦ l[m]?) heq
    rw [List.getElem?_eq_getElem hm₁, List.getElem?_eq_getElem hm₂, Option.some.injEq,
      getElem_wordAt, getElem_wordAt, Nat.zero_add, shiftSeq_apply] at hget
    rwa [show n + (j + m) = n + j + m by omega] at hget
  obtain ⟨z, hzM, hzC⟩ :=
    (isClosed_minimalLimitSubshift hr c).isCompact.inter_iInter_nonempty C hclC hfip
  let w : List (Fin r) := wordAt y 0 M
  have hw_not : w ∉ forbiddenWordsAt hr c (encodeWord w + 1) :=
    (exists_mem_word_iff_not_mem_forbiddenWordsAt hr c w).mp ⟨y, hy, 0, by rw [length_wordAt]⟩
  obtain ⟨k, hk⟩ := (occurs_every_mem_iff_not_mem_forbiddenWordsAt hr c w).mpr hw_not z hzM
  rw [show w.length = M from length_wordAt y 0 M] at hk
  exact (Set.mem_iInter.mp hzC k) hk

/-- Set of codes `encodeWord w` of finite words occurring as factors in `S : Set (ℕ → Fin r)`. -/
def subshiftWordCodes {r : ℕ} (S : Set (ℕ → Fin r)) : Set ℕ :=
  {n : ℕ | ∃ w : List (Fin r), encodeWord w = n ∧ ∃ y ∈ S, ∃ k : ℕ, wordAt y k w.length = w}

/-- Code characterization of `subshiftWordCodes S` on `encodeWord w`. -/
@[scoped simp] theorem encodeWord_mem_subshiftWordCodes {r : ℕ} (S : Set (ℕ → Fin r))
    (w : List (Fin r)) :
    encodeWord w ∈ subshiftWordCodes S ↔ ∃ y ∈ S, ∃ k : ℕ, wordAt y k w.length = w :=
  ⟨fun ⟨_, hw', hex⟩ ↦ (encodeWord_injective r hw').symm ▸ hex, fun hex ↦ ⟨w, rfl, hex⟩⟩

private def subwordsNat (u : List ℕ) : List (List ℕ) :=
  (List.range (u.length + 1)).flatMap fun k ↦
    (List.range (u.length + 1 - k)).map fun m ↦ (u.drop k).take m

private lemma primrec_subwordsNat : Primrec subwordsNat := by
  have hk_l : Primrec (fun u : List ℕ ↦ List.range (u.length + 1)) :=
    Primrec.list_range.comp (Primrec.succ.comp Primrec.list_length)
  have hm_l : Primrec (fun p : List ℕ × ℕ ↦ List.range (p.1.length + 1 - p.2)) :=
    Primrec.list_range.comp
      (Primrec.nat_sub.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.fst)) Primrec.snd)
  have hslice : Primrec₂ (fun (p : List ℕ × ℕ) (m : ℕ) ↦ (p.1.drop p.2).take m) :=
    Primrec.list_take.comp Primrec.snd
      (Primrec.list_drop.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
  exact Primrec.list_flatMap hk_l (Primrec.list_map hm_l hslice)

private def wordsOfLenNat (r : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | m + 1 => (List.range r).flatMap fun a ↦ (wordsOfLenNat r m).map (a :: ·)

private lemma primrec_wordsOfLenNat (r : ℕ) : Primrec (wordsOfLenNat r) := by
  let step : List (List ℕ) → List (List ℕ) :=
    fun ws ↦ (List.range r).flatMap fun a ↦ ws.map (a :: ·)
  have hcons_map : Primrec₂ (fun (ws : List (List ℕ)) (a : ℕ) ↦ ws.map (a :: ·)) :=
    (Primrec.list_map Primrec.fst
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  have hstep : Primrec step := Primrec.list_flatMap (Primrec.const (List.range r)) hcons_map
  have hrec := Primrec.nat_rec' Primrec.id (Primrec.const ([[]] : List (List ℕ)))
    (hstep.comp (Primrec.snd.comp Primrec.snd)).to₂
  refine hrec.of_eq fun m ↦ ?_
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg step ih

private lemma mem_wordsOfLenNat_iff (r m : ℕ) (l : List ℕ) :
    l ∈ wordsOfLenNat r m ↔ l.length = m ∧ ∀ a ∈ l, a < r := by
  induction m generalizing l with
  | zero =>
    simp only [wordsOfLenNat, List.mem_singleton, List.length_eq_zero_iff]
    exact ⟨fun h ↦ ⟨h, fun _ ha ↦ False.elim (List.not_mem_nil (h ▸ ha))⟩, fun h ↦ h.1⟩
  | succ m ih =>
    simp only [wordsOfLenNat, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨a, ha, u, hu, rfl⟩
      obtain ⟨hlen, hall⟩ := (ih u).mp hu
      refine ⟨by simp only [List.length_cons, hlen], fun x hx ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxu
      · exact ha
      · exact hall x hxu
    · rintro ⟨hlen, hall⟩
      cases l with
      | nil => cases hlen
      | cons a u =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        exact ⟨a, hall a List.mem_cons_self, u,
          (ih u).mpr ⟨hlen, fun x hx ↦ hall x (List.mem_cons_of_mem a hx)⟩, rfl⟩

private def codeNotMemBool (codes : List ℕ) (x : ℕ) : Bool :=
  codes.foldl (fun acc y ↦ acc && !decide (x = y)) true

private lemma primrec₂_codeNotMemBool : Primrec₂ codeNotMemBool := by
  have hcmp : Primrec (fun q : (List ℕ × ℕ) × (Bool × ℕ) ↦ decide (q.1.2 = q.2.2)) :=
    (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).decide
  have hneq := Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.not.comp hcmp)
  exact (Primrec.list_foldl Primrec.fst (Primrec.const true) hneq.to₂).to₂

private lemma codeNotMemBool_eq_true_iff (codes : List ℕ) (x : ℕ) :
    codeNotMemBool codes x = true ↔ x ∉ codes := by
  suffices ∀ init : Bool,
      codes.foldl (fun acc y ↦ acc && !decide (x = y)) init = true ↔ init = true ∧ x ∉ codes by
    simpa only [codeNotMemBool, true_and] using this true
  induction codes with
  | nil =>
    intro init
    simp
  | cons y ys ih =>
    intro init
    rw [List.foldl_cons, ih]
    cases init with
    | false => simp
    | true =>
      by_cases hxy : x = y
      · subst hxy
        simp
      · simp [hxy]

private lemma computableIn_list_all_nat {O : Set (ℕ →. ℕ)} {α β : Type*}
    [Primcodable α] [Primcodable β] (d : β) {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : ComputableIn₂ O p) : ComputableIn O (fun a ↦ (f a).all (p a)) := by
  have hlen : ComputableIn O (fun a : α ↦ (f a).length) :=
    (Primrec.list_length.comp hf).computableIn
  have hget : Primrec (fun q : α × (ℕ × Bool) ↦ (f q.1).getD q.2.1 d) :=
    (Primrec.list_getD d).comp (hf.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)
  have hstep : ComputableIn₂ O (fun (a : α) (ib : ℕ × Bool) ↦ ib.2 && p a ((f a).getD ib.1 d)) :=
    Primrec.and.computableIn.comp
      ((ComputableIn.snd.comp ComputableIn.snd).pair
        (hp.comp (ComputableIn.fst.pair hget.computableIn)))
  have hrec := ComputableIn.nat_rec hlen (ComputableIn.const true) hstep
  have heq_fn : ∀ a : α,
      Nat.rec (motive := fun _ ↦ Bool) true (fun i acc ↦ acc && p a ((f a).getD i d))
        (f a).length = (f a).all (p a) := fun a ↦ by
    suffices ∀ k ≤ (f a).length,
        Nat.rec (motive := fun _ ↦ Bool) true (fun i acc ↦ acc && p a ((f a).getD i d)) k =
          ((f a).take k).all (p a) by
      simpa only [List.take_length] using this (f a).length le_rfl
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk_lt : k < (f a).length := Nat.lt_of_succ_le hk
      have htake : (f a).take (k + 1) = (f a).take k ++ [(f a)[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk_lt]
        rfl
      have hget_eq : (f a).getD k d = (f a)[k] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_lt, Option.getD_some]
      change (Nat.rec (motive := fun _ ↦ Bool) true
          (fun i acc ↦ acc && p a ((f a).getD i d)) k && p a ((f a).getD k d)) =
        ((f a).take (k + 1)).all (p a)
      rw [ih (Nat.le_of_lt hk_lt), hget_eq, htake, List.all_append, List.all_cons, List.all_nil,
        Bool.and_true]
  exact hrec.of_eq fun a ↦ congrArg Part.some (heq_fn a)

private lemma hasAdmissiblePrefix_iff_wordsOfLenNat {r : ℕ} (hr : 1 ≤ r) (c : ℕ → Fin r)
    (F : List (List (Fin r))) :
    HasAdmissiblePrefix hr c F ↔
      ∀ m : ℕ, ∃ l ∈ wordsOfLenNat r m, ∀ v ∈ subwordsNat l,
        Encodable.encode v ∈ occursInfOftenCodes c ∧ Encodable.encode v ∉ F.map encodeWord := by
  refine forall_congr' fun m ↦ ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    let w : List (Fin r) := wordAt (padWord hr u) 0 m
    let l : List ℕ := w.map Fin.val
    have hl_mem : l ∈ wordsOfLenNat r m := by
      rw [mem_wordsOfLenNat_iff]
      refine ⟨by simp only [l, w, List.length_map, length_wordAt], fun a ha ↦ ?_⟩
      rcases List.mem_map.mp ha with ⟨x, _, rfl⟩
      exact x.2
    refine ⟨l, hl_mem, fun v hv ↦ ?_⟩
    simp only [subwordsNat, List.mem_flatMap, List.mem_range, List.mem_map] at hv
    obtain ⟨k, hk, d, hd, rfl⟩ := hv
    have hkd : k + d ≤ w.length := by
      have hlen_l : l.length = w.length := List.length_map Fin.val
      omega
    have hfac := hu k d hkd
    have hcode : encodeWord ((w.drop k).take d) = Encodable.encode ((l.drop k).take d) := by
      simp only [encodeWord, l, List.map_take, List.map_drop]
    rw [← hcode, encodeWord_mem_occursInfOftenCodes]
    refine ⟨hfac.1, fun hmem_map ↦ ?_⟩
    rcases List.mem_map.mp hmem_map with ⟨z, hzF, hz_eq⟩
    exact hfac.2 (encodeWord_injective r hz_eq ▸ hzF)
  · rintro ⟨l, hl_mem, hl_sub⟩
    obtain ⟨hlen, hall⟩ := (mem_wordsOfLenNat_iff r m l).mp hl_mem
    have hsome : (listNatToFin r l).isSome = true := by
      rw [listNatToFin_isSome_iff, List.all_eq_true]
      exact fun a ha ↦ decide_eq_true (hall a ha)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hsome
    have hw_val : w.map Fin.val = l := map_val_of_listNatToFin_eq_some hw
    have hw_len : w.length = m := by
      have hm := congrArg List.length hw_val
      rwa [List.length_map, hlen] at hm
    let u : Fin m → Fin r := fun i ↦ w[i.1]'(hw_len.symm ▸ i.2)
    have hpad : wordAt (padWord hr u) 0 m = w := by
      refine List.ext_getElem (by simp only [length_wordAt, hw_len]) fun i hi₁ hi₂ ↦ ?_
      rw [getElem_wordAt]
      have him : i < m := hw_len ▸ hi₂
      simp only [Nat.zero_add, padWord, him, ↓reduceDIte, u]
    refine ⟨u, fun k d hkd ↦ ?_⟩
    rw [hpad] at hkd ⊢
    have hmem_sub : ((w.drop k).take d).map Fin.val ∈ subwordsNat l := by
      simp only [subwordsNat, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨k, by omega, d, by omega, by simp only [← hw_val, List.map_take, List.map_drop]⟩
    obtain ⟨hocc_code, hnot_code⟩ := hl_sub _ hmem_sub
    exact ⟨(encodeWord_mem_occursInfOftenCodes c _).mp hocc_code,
      fun hmemF ↦ hnot_code (List.mem_map_of_mem hmemF)⟩

private def subwordCodesNat (lc : ℕ) : List ℕ :=
  (subwordsNat (Denumerable.ofNat (List ℕ) lc)).map Encodable.encode

private lemma primrec_subwordCodesNat : Primrec subwordCodesNat :=
  Primrec.list_map (primrec_subwordsNat.comp (Primrec.ofNat (List ℕ)))
    (Primrec.encode.comp Primrec.snd).to₂

private lemma all_subwordCodesNat (l : List ℕ) (f : ℕ → Bool) :
    (subwordCodesNat (Encodable.encode l)).all f =
      (subwordsNat l).all (fun v ↦ f (Encodable.encode v)) := by
  dsimp only [subwordCodesNat]
  rw [Denumerable.ofNat_encode, List.all_map]
  rfl

private def wordCodesOfLenNat (r m : ℕ) : List ℕ := (wordsOfLenNat r m).map Encodable.encode

private lemma primrec_wordCodesOfLenNat (r : ℕ) : Primrec (wordCodesOfLenNat r) :=
  Primrec.list_map (primrec_wordsOfLenNat r) (Primrec.encode.comp Primrec.snd).to₂

private lemma all_wordCodesOfLenNat (r m : ℕ) (g : ℕ → Bool) :
    (wordCodesOfLenNat r m).all g =
      (wordsOfLenNat r m).all (fun l ↦ g (Encodable.encode l)) := by
  dsimp only [wordCodesOfLenNat]
  rw [List.all_map]
  rfl

private def notMemDecodedBool (k x : ℕ) : Bool :=
  codeNotMemBool (Denumerable.ofNat (List ℕ) k) x

private lemma primrec₂_notMemDecodedBool : Primrec₂ notMemDecodedBool :=
  primrec₂_codeNotMemBool.comp ((Primrec.ofNat (List ℕ)).comp Primrec.fst) Primrec.snd

private lemma notMemDecodedBool_eq_true_iff (k x : ℕ) :
    notMemDecodedBool k x = true ↔ x ∉ Denumerable.ofNat (List ℕ) k :=
  codeNotMemBool_eq_true_iff _ x

private lemma computableIn_admCodes_jump3 {r : ℕ} (c : ℕ → Fin r) :
    ∃ bNat : ℕ → Bool, ComputableIn {(cGraph c).jump.jump.jump.oracle} bNat ∧
      ∀ k : ℕ, bNat k = true ↔
        ∀ m : ℕ, ∃ l ∈ wordsOfLenNat r m, ∀ v ∈ subwordsNat l,
          Encodable.encode v ∈ occursInfOftenCodes c ∧
            Encodable.encode v ∉ Denumerable.ofNat (List ℕ) k := by
  let O₂ : Set ℕ := (cGraph c).jump.jump
  obtain ⟨bInf, hbInf_comp, hbInf_iff⟩ := isSigma_zero_iff.1
    (isSigma_zero_mem_iff_turingReducible.2 (turingReducible_occursInfOftenCodes_jump_jump c))
  have hv_raw := Primrec.and.computableIn.comp
    ((hbInf_comp.comp ComputableIn.snd).pair
      (primrec₂_notMemDecodedBool.computableIn.comp
        ((ComputableIn.fst.comp (ComputableIn.fst (α := ℕ × ℕ) (β := ℕ))).pair ComputableIn.snd)))
  have hv_ok : ComputableIn₂ {O₂.oracle}
      (fun (kl : ℕ × ℕ) (vc : ℕ) ↦ bInf vc && notMemDecodedBool kl.1 vc) :=
    Eq.mp (congrArg (ComputableIn {O₂.oracle}) (funext fun ⟨⟨_, _⟩, _⟩ ↦ rfl)) hv_raw
  have hw_ok := computableIn_list_all_nat (0 : ℕ) (primrec_subwordCodesNat.comp Primrec.snd) hv_ok
  have hw_not_raw := Primrec.not.computableIn.comp
    (hw_ok.comp ((ComputableIn.fst.comp (ComputableIn.fst (α := ℕ × ℕ) (β := ℕ))).pair
      ComputableIn.snd))
  have hw_not_ok : ComputableIn₂ {O₂.oracle}
      (fun (km : ℕ × ℕ) (lc : ℕ) ↦ !(subwordCodesNat lc).all (fun vc ↦
        bInf vc && notMemDecodedBool km.1 vc)) :=
    Eq.mp (congrArg (ComputableIn {O₂.oracle}) (funext fun ⟨⟨_, _⟩, _⟩ ↦ rfl)) hw_not_raw
  have hm_none :=
    computableIn_list_all_nat (0 : ℕ) ((primrec_wordCodesOfLenNat r).comp Primrec.snd) hw_not_ok
  let bMat : ℕ × ℕ → Bool := fun km ↦
    !(wordCodesOfLenNat r km.2).all (fun lc ↦
      !(subwordCodesNat lc).all (fun vc ↦ bInf vc && notMemDecodedBool km.1 vc))
  have hm_any : ComputableIn {O₂.oracle} bMat :=
    Eq.mp (congrArg (ComputableIn {O₂.oracle}) (funext fun ⟨_, _⟩ ↦ rfl))
      (Primrec.not.computableIn.comp hm_none)
  have hpi : IsPi O₂ 1
      (fun k : ℕ ↦ ∀ m : ℕ, ∃ l ∈ wordsOfLenNat r m, ∀ v ∈ subwordsNat l,
        Encodable.encode v ∈ occursInfOftenCodes c ∧
          Encodable.encode v ∉ Denumerable.ofNat (List ℕ) k) := by
    refine isPi_succ_iff.2 ⟨fun km ↦ bMat km = true,
      isSigma_zero_iff.2 ⟨bMat, hm_any, fun _ ↦ Iff.rfl⟩, fun k ↦ forall_congr' fun m ↦ ?_⟩
    dsimp only [bMat]
    rw [Bool.not_eq_true', all_wordCodesOfLenNat, List.all_eq_false]
    refine (exists_congr fun l ↦ and_congr_right fun _ ↦ ?_).symm
    rw [Bool.not_eq_true', Bool.not_eq_false, all_subwordCodesNat, List.all_eq_true]
    exact forall_congr' fun v ↦ forall_congr' fun _ ↦ by
      rw [Bool.and_eq_true, hbInf_iff, notMemDecodedBool_eq_true_iff]
  exact isSigma_zero_iff.1 (isDelta_two_iff_isSigma_zero_jump.1 hpi.delta_succ)

private def allLtBool (r : ℕ) (l : List ℕ) : Bool :=
  l.foldl (fun acc a ↦ acc && decide (a < r)) true

private lemma primrec_allLtBool (r : ℕ) : Primrec (allLtBool r) := by
  have hlt : Primrec (fun q : List ℕ × (Bool × ℕ) ↦ decide (q.2.2 < r)) :=
    (Primrec.nat_lt.comp (Primrec.snd.comp Primrec.snd) (Primrec.const r)).decide
  exact Primrec.list_foldl Primrec.id (Primrec.const true)
    (Primrec.and.comp (Primrec.fst.comp Primrec.snd) hlt).to₂

private lemma allLtBool_eq_all (r : ℕ) (l : List ℕ) :
    allLtBool r l = l.all (fun a ↦ decide (a < r)) := by
  suffices ∀ init : Bool,
      l.foldl (fun acc a ↦ acc && decide (a < r)) init = (init && l.all (fun a ↦ decide (a < r))) by
    simpa only [allLtBool, Bool.true_and] using this true
  induction l with
  | nil =>
    intro init
    simp
  | cons a t ih =>
    intro init
    rw [List.foldl_cons, ih, List.all_cons, Bool.and_assoc]

private lemma computableIn_forbiddenCodesAt {r : ℕ} (hr : 1 ≤ r) (c : ℕ → Fin r) :
    ComputableIn {(cGraph c).jump.jump.jump.oracle}
      (fun s : ℕ ↦ Encodable.encode ((forbiddenWordsAt hr c s).map encodeWord)) := by
  obtain ⟨bAdm, hbAdm_comp, hbAdm_iff⟩ := computableIn_admCodes_jump3 c
  let O₃ : Set (ℕ →. ℕ) := {(cGraph c).jump.jump.jump.oracle}
  let consCode : ℕ × ℕ → ℕ := fun sp ↦ Encodable.encode (sp.1 :: Denumerable.ofNat (List ℕ) sp.2)
  have hcons_prim : Primrec consCode :=
    Primrec.encode.comp
      (Primrec.list_cons.comp Primrec.fst ((Primrec.ofNat (List ℕ)).comp Primrec.snd))
  let stepCode : ℕ × ℕ → ℕ := fun sp ↦
    cond (allLtBool r (Denumerable.ofNat (List ℕ) sp.1) && bAdm (consCode sp)) (consCode sp) sp.2
  have hstep : ComputableIn₂ O₃ (fun (_ : ℕ) (sp : ℕ × ℕ) ↦ stepCode sp) := by
    have hs_idx : ComputableIn O₃ (fun p : ℕ × (ℕ × ℕ) ↦ p.2.1) :=
      ComputableIn.fst.comp ComputableIn.snd
    have hprev : ComputableIn O₃ (fun p : ℕ × (ℕ × ℕ) ↦ p.2.2) :=
      ComputableIn.snd.comp ComputableIn.snd
    have hvalid := ((primrec_allLtBool r).comp (Primrec.ofNat (List ℕ))).computableIn.comp hs_idx
    have hcons : ComputableIn O₃ (fun p : ℕ × (ℕ × ℕ) ↦ consCode p.2) :=
      hcons_prim.computableIn.comp ComputableIn.snd
    have hguard := Primrec.and.computableIn.comp (hvalid.pair (hbAdm_comp.comp hcons))
    have hcond_p : Primrec (fun q : Bool × (ℕ × ℕ) ↦ cond q.1 q.2.1 q.2.2) :=
      Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
    exact hcond_p.computableIn.comp (hguard.pair (hcons.pair hprev))
  have hrec := ComputableIn.nat_rec (O := O₃) ComputableIn.id
    (ComputableIn.const (α := ℕ) (Encodable.encode ([] : List ℕ))) hstep
  have heq_rec : ∀ s : ℕ,
      Nat.rec (motive := fun _ ↦ ℕ) (Encodable.encode ([] : List ℕ))
        (fun n b ↦ stepCode (n, b)) s =
        Encodable.encode ((forbiddenWordsAt hr c s).map encodeWord) := fun s ↦ by
    induction s with
    | zero => rfl
    | succ s ih =>
      change stepCode (s, Nat.rec (Encodable.encode ([] : List ℕ)) (fun n b ↦ stepCode (n, b)) s) =
        Encodable.encode ((forbiddenWordsAt hr c (s + 1)).map encodeWord)
      rw [ih]
      dsimp only [stepCode, consCode]
      rw [Denumerable.ofNat_encode]
      cases hd : listNatToFin r (Denumerable.ofNat (List ℕ) s) with
      | none =>
        have hfalse : allLtBool r (Denumerable.ofNat (List ℕ) s) = false := by
          rw [allLtBool_eq_all, ← listNatToFin_isSome_iff, hd]
          rfl
        simp only [forbiddenWordsAt, hd, hfalse, Bool.false_and]
        rfl
      | some w =>
        have htrue : allLtBool r (Denumerable.ofNat (List ℕ) s) = true := by
          rw [allLtBool_eq_all, ← listNatToFin_isSome_iff, hd]
          rfl
        have hw_code : encodeWord w = s := by
          dsimp only [encodeWord]
          rw [map_val_of_listNatToFin_eq_some hd]
          exact Denumerable.encode_ofNat s
        have hadm_eq :
            (bAdm (Encodable.encode (s :: (forbiddenWordsAt hr c s).map encodeWord)) = true) ↔
              HasAdmissiblePrefix hr c (w :: forbiddenWordsAt hr c s) := by
          rw [hbAdm_iff, Denumerable.ofNat_encode,
            hasAdmissiblePrefix_iff_wordsOfLenNat hr c (w :: forbiddenWordsAt hr c s)]
          simp only [List.map_cons, hw_code]
        simp only [forbiddenWordsAt, hd, htrue, Bool.true_and]
        split_ifs with hadm
        · rw [hadm_eq.mpr hadm]
          simp only [List.map_cons, hw_code]
          rfl
        · rw [Bool.eq_false_iff.mpr fun hbt ↦ hadm (hadm_eq.mp hbt)]
          rfl
  exact hrec.of_eq fun s ↦ congrArg Part.some (heq_rec s)

/-- **Three-Jump Effective Minimal Subshift Theorem**: for `1 ≤ r` and `c : ℕ → Fin r`, the
extensible-word language of `minimalLimitSubshift hr c` reduces to `(cGraph c).jump.jump.jump`. -/
theorem turingReducible_subshiftWordCodes_minimalLimitSubshift {r : ℕ} (hr : 1 ≤ r)
    (c : ℕ → Fin r) :
    (subshiftWordCodes (minimalLimitSubshift hr c)).oracle ≤ᵀ
      (cGraph c).jump.jump.jump.oracle := by
  rw [Set.turingReducible_iff_computableIn_indicator]
  let O₃ : Set (ℕ →. ℕ) := {(cGraph c).jump.jump.jump.oracle}
  have hvalid : ComputableIn O₃ (fun n : ℕ ↦ allLtBool r (Denumerable.ofNat (List ℕ) n)) :=
    ((primrec_allLtBool r).comp (Primrec.ofNat (List ℕ))).computableIn
  have hlist_at := (computableIn_forbiddenCodesAt hr c).comp Primrec.succ.computableIn
  have hnot_mem := primrec₂_notMemDecodedBool.computableIn.comp (hlist_at.pair ComputableIn.id)
  have hind : ComputableIn O₃ (fun n : ℕ ↦
      cond (allLtBool r (Denumerable.ofNat (List ℕ) n) &&
        notMemDecodedBool (Encodable.encode ((forbiddenWordsAt hr c (n + 1)).map encodeWord)) n)
        (1 : ℕ) 0) :=
    (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).computableIn.comp
      (Primrec.and.computableIn.comp (hvalid.pair hnot_mem))
  have heq_ind : ∀ n : ℕ,
      cond (allLtBool r (Denumerable.ofNat (List ℕ) n) &&
        notMemDecodedBool (Encodable.encode ((forbiddenWordsAt hr c (n + 1)).map encodeWord)) n)
        (1 : ℕ) 0 =
        (subshiftWordCodes (minimalLimitSubshift hr c)).indicator 1 n := fun n ↦ by
    dsimp only [notMemDecodedBool]
    rw [Denumerable.ofNat_encode]
    cases hd : listNatToFin r (Denumerable.ofNat (List ℕ) n) with
    | none =>
      have hfalse : allLtBool r (Denumerable.ofNat (List ℕ) n) = false := by
        rw [allLtBool_eq_all, ← listNatToFin_isSome_iff, hd]
        rfl
      have hnmem : n ∉ subshiftWordCodes (minimalLimitSubshift hr c) := by
        rintro ⟨w, rfl, _⟩
        have hsome : listNatToFin r (Denumerable.ofNat (List ℕ) (encodeWord w)) = some w := by
          dsimp only [encodeWord]
          rw [Denumerable.ofNat_encode]
          exact listNatToFin_map_val w
        rw [hsome] at hd
        cases hd
      rw [Set.indicator_of_notMem hnmem, hfalse, Bool.false_and]
      rfl
    | some w =>
      have htrue : allLtBool r (Denumerable.ofNat (List ℕ) n) = true := by
        rw [allLtBool_eq_all, ← listNatToFin_isSome_iff, hd]
        rfl
      have hw_code : encodeWord w = n := by
        dsimp only [encodeWord]
        rw [map_val_of_listNatToFin_eq_some hd]
        exact Denumerable.encode_ofNat n
      by_cases hmem : w ∈ forbiddenWordsAt hr c (n + 1)
      · have hnmem_set : n ∉ subshiftWordCodes (minimalLimitSubshift hr c) := by
          rw [← hw_code, encodeWord_mem_subshiftWordCodes]
          exact fun h ↦
            (hw_code ▸ (exists_mem_word_iff_not_mem_forbiddenWordsAt hr c w).mp h) hmem
        have hmem_code : n ∈ (forbiddenWordsAt hr c (n + 1)).map encodeWord :=
          List.mem_map.mpr ⟨w, hmem, hw_code⟩
        have hbf : codeNotMemBool ((forbiddenWordsAt hr c (n + 1)).map encodeWord) n = false :=
          Bool.eq_false_iff.mpr fun hbt ↦ ((codeNotMemBool_eq_true_iff _ n).mp hbt) hmem_code
        rw [Set.indicator_of_notMem hnmem_set, htrue, hbf, Bool.and_false]
        rfl
      · have hw_not : w ∉ forbiddenWordsAt hr c (encodeWord w + 1) := by rwa [hw_code]
        have hmem_set : n ∈ subshiftWordCodes (minimalLimitSubshift hr c) := by
          rw [← hw_code, encodeWord_mem_subshiftWordCodes]
          exact (exists_mem_word_iff_not_mem_forbiddenWordsAt hr c w).mpr hw_not
        have hnmem_code : n ∉ (forbiddenWordsAt hr c (n + 1)).map encodeWord := fun hc_mem ↦ by
          rcases List.mem_map.mp hc_mem with ⟨v, hv, hv_eq⟩
          exact hmem (encodeWord_injective r (hv_eq.trans hw_code.symm) ▸ hv)
        have hbt : codeNotMemBool ((forbiddenWordsAt hr c (n + 1)).map encodeWord) n = true :=
          (codeNotMemBool_eq_true_iff _ n).mpr hnmem_code
        rw [Set.indicator_of_mem hmem_set, Pi.one_apply, htrue, hbt, Bool.and_true]
        rfl
  exact hind.of_eq fun n ↦ congrArg Part.some (heq_ind n)

/-! ### 4. Window specifications and compiled sharpness counterexample on `Fin 2` -/

/-- Pure-data specification of a finite word window on a symbolic sequence: starting shift offset,
window length, and target natural-number color pattern. -/
structure WordWindowSpec where
  /-- Starting shift index at which the window begins. -/
  offset : ℕ
  /-- Number of consecutive symbols inspected by the window. -/
  windowLen : ℕ
  /-- Target list of natural-number palette values across the window. -/
  pattern : List ℕ

/-- Sequence `x : ℕ → Fin r` matches `spec` when the factor at `spec.offset` of length
`spec.windowLen` has color values `spec.pattern`. -/
def MatchesWindow {r : ℕ} (spec : WordWindowSpec) (x : ℕ → Fin r) : Prop :=
  (wordAt x spec.offset spec.windowLen).map Fin.val = spec.pattern

/-- Window specification for the transient initial pair `[0, 0]` at offset `0` of length `2`. -/
def transientPrefixSpec : WordWindowSpec := { offset := 0, windowLen := 2, pattern := [0, 0] }

/-- Window specification for the shifted alternating triple `[0, 1, 0]` at offset `1`. -/
def shiftedAltSpec : WordWindowSpec := { offset := 1, windowLen := 3, pattern := [0, 1, 0] }

/-- Eventually alternating `2`-coloring `0, 0, 1, 0, 1, 0, 1, ...` equal to `0` at `0` and
`(01)^∞` from index `1` onward. -/
def eventualAltColoring : ℕ → Fin 2 :=
  fun n ↦ if n = 0 then 0 else if n % 2 = 1 then 0 else 1

/-- Purely alternating `2`-coloring `0, 1, 0, 1, ...` starting with `0` at even indices. -/
def altZeroOne : ℕ → Fin 2 := fun n ↦ if n % 2 = 0 then 0 else 1

/-- Purely alternating `2`-coloring `1, 0, 1, 0, ...` starting with `1` at even indices. -/
def altOneZero : ℕ → Fin 2 := fun n ↦ if n % 2 = 0 then 1 else 0

/-- `eventualAltColoring` matches `transientPrefixSpec` at offset `0` of length `2`. -/
theorem matchesWindow_transientPrefixSpec_eventualAlt :
    MatchesWindow transientPrefixSpec eventualAltColoring :=
  rfl

/-- `transientPrefixSpec` is matched by `eventualAltColoring` and refuted by `altZeroOne`. -/
theorem matchesWindow_transientPrefixSpec :
    MatchesWindow transientPrefixSpec eventualAltColoring ∧
      ¬ MatchesWindow transientPrefixSpec altZeroOne := by
  refine ⟨matchesWindow_transientPrefixSpec_eventualAlt, fun h ↦ ?_⟩
  have h1 := congrArg (fun l : List ℕ ↦ l[1]?) h
  dsimp only [MatchesWindow, transientPrefixSpec, wordAt] at h1
  exact absurd h1 (by decide)

/-- `shiftedAltSpec` is matched simultaneously by `eventualAltColoring` and `altOneZero`. -/
theorem matchesWindow_shiftedAltSpec :
    MatchesWindow shiftedAltSpec eventualAltColoring ∧ MatchesWindow shiftedAltSpec altOneZero :=
  ⟨rfl, rfl⟩

/-- The alternating sequence `altZeroOne` (`0, 1, 0, 1, ...`) is uniformly recurrent. -/
theorem isUniformlyRecurrent_altZeroOne : IsUniformlyRecurrent altZeroOne := by
  refine isUniformlyRecurrent_of_periodic (p := 2) (by omega) fun n ↦ ?_
  dsimp only [altZeroOne]
  rw [Nat.add_mod_right]

/-- The alternating sequence `altOneZero` (`1, 0, 1, 0, ...`) is uniformly recurrent. -/
theorem isUniformlyRecurrent_altOneZero : IsUniformlyRecurrent altOneZero := by
  refine isUniformlyRecurrent_of_periodic (p := 2) (by omega) fun n ↦ ?_
  dsimp only [altOneZero]
  rw [Nat.add_mod_right]

/-- `eventualAltColoring` is proximal to `altOneZero` (`shiftSeq 2` makes them identical). -/
theorem areProximal_eventualAltColoring_altOneZero :
    AreProximal eventualAltColoring altOneZero := by
  refine fun _ ↦ ⟨2, fun m _ ↦ ?_⟩
  dsimp only [shiftSeq, eventualAltColoring, altOneZero]
  have hmod : (2 + m) % 2 = m % 2 := by omega
  by_cases hm : m % 2 = 0
  · simp [hmod, hm]
  · have hm1 : m % 2 = 1 := by omega
    simp [hmod, hm1]

/-- `eventualAltColoring` and `altOneZero` satisfy `HasJointReturn`. -/
theorem hasJointReturn_eventualAltColoring_altOneZero :
    HasJointReturn eventualAltColoring altOneZero :=
  hasJointReturn_of_uniformlyRecurrent_of_proximal
    isUniformlyRecurrent_altOneZero areProximal_eventualAltColoring_altOneZero

/-- **Sharpness of Proximality**: `eventualAltColoring` and `altZeroOne` are not proximal. -/
theorem not_areProximal_eventualAltColoring_altZeroOne :
    ¬ AreProximal eventualAltColoring altZeroOne := by
  intro hprox
  obtain ⟨n, hn⟩ := hprox 2
  by_cases hn0 : n = 0
  · subst hn0
    exact Fin.zero_ne_one (hn 1 (by omega))
  · have h0 : shiftSeq n eventualAltColoring 0 = shiftSeq n altZeroOne 0 := hn 0 (by omega)
    dsimp only [shiftSeq, eventualAltColoring, altZeroOne] at h0
    rw [Nat.add_zero] at h0
    by_cases hodd : n % 2 = 1
    · simp [hn0, hodd] at h0
    · have hev : n % 2 = 0 := by omega
      simp [hn0, hev] at h0

/-- **Sharpness of Joint Return**: `eventualAltColoring` and `altZeroOne` have no joint return
times beyond `L = 2`. -/
theorem not_hasJointReturn_eventualAltColoring_altZeroOne :
    ¬ HasJointReturn eventualAltColoring altZeroOne :=
  fun hjr ↦ not_areProximal_eventualAltColoring_altZeroOne hjr.areProximal

private lemma shiftSeq_odd_eventualAltColoring {k : ℕ} :
    shiftSeq (2 * k + 1) eventualAltColoring = altZeroOne := by
  funext m
  dsimp only [shiftSeq, eventualAltColoring, altZeroOne]
  by_cases hm : m % 2 = 0
  · simp [show (2 * k + 1 + m) % 2 = 1 by omega, hm]
  · simp [show (2 * k + 1 + m) % 2 = 0 by omega, hm]

private lemma shiftSeq_pos_even_eventualAltColoring {k : ℕ} :
    shiftSeq (2 * k + 2) eventualAltColoring = altOneZero := by
  funext m
  dsimp only [shiftSeq, eventualAltColoring, altOneZero]
  by_cases hm : m % 2 = 0
  · simp [show (2 * k + 2 + m) % 2 = 0 by omega, hm]
  · simp [show (2 * k + 2 + m) % 2 = 1 by omega, hm]

private lemma shiftSeq_one_altOneZero : shiftSeq 1 altOneZero = altZeroOne := by
  funext m
  dsimp only [shiftSeq, altOneZero, altZeroOne]
  by_cases hm : m % 2 = 0
  · simp [show (1 + m) % 2 = 1 by omega, hm]
  · simp [show (1 + m) % 2 = 0 by omega, hm]

/-- **Sharpness inside `minimalLimitSubshift`**: `altZeroOne` belongs to
`minimalLimitSubshift (Nat.le_succ 1) eventualAltColoring` and is uniformly recurrent, yet is
neither proximal to nor jointly returning with `eventualAltColoring`. -/
theorem mem_minimalLimitSubshift_altZeroOne_and_not_hasJointReturn :
    altZeroOne ∈ minimalLimitSubshift (Nat.le_succ 1) eventualAltColoring ∧
      IsUniformlyRecurrent altZeroOne ∧
      ¬ AreProximal eventualAltColoring altZeroOne ∧
      ¬ HasJointReturn eventualAltColoring altZeroOne := by
  refine ⟨?_, isUniformlyRecurrent_altZeroOne,
    not_areProximal_eventualAltColoring_altZeroOne,
    not_hasJointReturn_eventualAltColoring_altZeroOne⟩
  obtain ⟨y, hy⟩ := minimalLimitSubshift_nonempty (Nat.le_succ 1) eventualAltColoring
  have hy_cases : y = altZeroOne ∨ y = altOneZero := by
    by_contra hne
    push Not at hne
    obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hne.1
    obtain ⟨m₁, hm₁⟩ := Function.ne_iff.mp hne.2
    obtain ⟨n, _, hag⟩ := hy.1 0 (max m₀ m₁ + 1)
    by_cases hodd : n % 2 = 1
    · rw [show n = 2 * (n / 2) + 1 by omega, shiftSeq_odd_eventualAltColoring] at hag
      exact hm₀ (hag m₀ (by omega)).symm
    · rw [show n = 2 * (n / 2 - 1) + 2 by omega, shiftSeq_pos_even_eventualAltColoring] at hag
      exact hm₁ (hag m₁ (by omega)).symm
  rcases hy_cases with rfl | rfl
  · exact hy
  · rw [← shiftSeq_one_altOneZero]
    exact shiftSeq_mem_minimalLimitSubshift (Nat.le_succ 1) eventualAltColoring hy 1

end Computability.SymbolicSubshift
