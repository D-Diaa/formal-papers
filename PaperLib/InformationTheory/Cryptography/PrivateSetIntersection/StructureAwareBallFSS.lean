module

public import PaperLib.InformationTheory.Cryptography.FunctionSecretSharing.DCF
public import PaperLib.InformationTheory.Cryptography.FunctionSecretSharing.DCFPrivacy
public import CslibFrontier.Probability.PMF.Uniform
public import Mathlib.Algebra.Field.ZMod

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum.Prime

/-!
# Succinct `d`-Dimensional `L_∞` Ball Function Secret Sharing from DCF

This module builds a succinct two-party function secret sharing scheme (`succinctBallDIF`) for
`d`-dimensional `L_∞` balls on unsigned `w`-bit coordinates directly on top of the stacked
`FunctionSecretSharing.{DCF,DCFPrivacy}` modules [BoyleGI2016; BoyleCGIKR2021], addressing the
succinct ball-encoding layer of Garimella–Rosulek–Singh [GarimellaRS2022] under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Clamped 1D intervals without wraparound (`clampedLo`, `clampedHi`, `mem_clampedInterval_iff`)**:
  maps each `w`-bit center coordinate `c` and radius `δ` to `[c - δ, min(2^w - 1, c + δ)]`,
  matching `|bitsToNat y - bitsToNat c| ≤ δ` exactly with zero modular wraparound.
* **Exact inside-ball payload recovery (`succinctBallDIF_eval_add_eq`)**: splits target payload `v`
  into additive shares `∑_r v_r = v`, masks outside branches with independent uniform offsets `u_r`,
  and runs `difGen` on each coordinate with payload `v_r - u_r`, recovering `v` exactly on every
  point inside `ballLinfBits δ x`.
* **Exact outside-ball uniformity (`succinctBallDIF_outOfBall_uniform`)**: at every point outside
  `ballLinfBits δ x` (whether one coordinate misses or all `d` coordinates miss), the reconstructed
  sum is exactly `PMF.uniformOfFintype G`, completely independent of `v`.
* **Succinct key size independent of `δ` (`succinctBallDIF_keySize_eq`)**: Party 1's key has zero
  offsets and encodes in exact bit-length `d * (2 * ((w + 1) * λ + (w + 1) * m + 2 * w + 1)) =
  O(d * w * (λ + m))`, exponentially smaller than `(2δ + 1)^d`.
* **Computational PRG key privacy (`succinctBallDIF_key_indistinguishable`,
  `succinctBallDIF_keys_indistinguishable`)**: a `d`-step uniform strict-PPT hybrid over
  `DCFPrivacy.dif_keys_indistinguishable` (backed by `DCFPrivacy.dcf_singleKey_indistinguishable`)
  shows Party 1's full encoded `d`-tuple of DIF keys is computationally indistinguishable from a
  `(x, δ, v)`-independent PPT simulator `succinctBallDIFSim`, and each coordinate key is directly
  indistinguishable from `uniformDIFKeyWord`.

## References

* [G. Garimella, M. Rosulek, J. Singh, *Structure-Aware Private Set Intersection, with Applications
  to Fuzzy Matching*][GarimellaRS2022]
* [E. Boyle, N. Gilboa, Y. Ishai, *Function Secret Sharing: Improvements and
  Extensions*][BoyleGI2016]
* [E. Boyle, N. Chandran, N. Gilboa, D. Gupta, Y. Ishai, N. Kumar, M. Rathee, *Function Secret
  Sharing for Mixed-Mode and Fixed-Point Secure Computation*][BoyleCGIKR2021]
-/

public section

open Cslib Cslib.Crypto Cslib.Probability Cslib.BitString
open PaperLib.InformationTheory.Cryptography.FunctionSecretSharing
open Turing.MultiTapeTM
open scoped ENNReal NNReal

namespace PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.StructureAware

/-! ### 1. Unsigned `w`-bit clamped 1D intervals and `L_∞` balls -/

section ClampedIntervals

/-- Equivalence between `Fin w → Bool` and `Fin (2 ^ w)` induced by `bitsToNat`. -/
noncomputable def bitsEquivFin (w : ℕ) : (Fin w → Bool) ≃ Fin (2 ^ w) :=
  Equiv.ofBijective (fun x ↦ ⟨bitsToNat x, bitsToNat_lt_two_pow x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ bitsToNat_injective (congrArg Fin.val h), by simp⟩)

/-- MSB-first `w`-bit encoding of a natural number `n` (canonical inverse of `bitsToNat` on
`n < 2 ^ w`). -/
noncomputable def natToBits (w n : ℕ) : Fin w → Bool :=
  if h : n < 2 ^ w then (bitsEquivFin w).symm ⟨n, h⟩ else fun _ ↦ false

/-- `bitsToNat` inverts `natToBits w` on every `n < 2 ^ w`. -/
theorem bitsToNat_natToBits {w n : ℕ} (hn : n < 2 ^ w) :
    bitsToNat (natToBits w n) = n := by
  simp only [natToBits, hn, ↓reduceDIte]
  exact congrArg Fin.val ((bitsEquivFin w).apply_symm_apply ⟨n, hn⟩)

/-- Clamped lower endpoint `max(0, c - δ)` of a 1D `w`-bit interval around `c`. -/
noncomputable def clampedLo (w δ : ℕ) (c : Fin w → Bool) : Fin w → Bool :=
  natToBits w (bitsToNat c - δ)

/-- Clamped upper endpoint `min(2^w - 1, c + δ)` of a 1D `w`-bit interval around `c`. -/
noncomputable def clampedHi (w δ : ℕ) (c : Fin w → Bool) : Fin w → Bool :=
  natToBits w (min (2 ^ w - 1) (bitsToNat c + δ))

/-- Exact decoding of `clampedLo`. -/
theorem bitsToNat_clampedLo (w δ : ℕ) (c : Fin w → Bool) :
    bitsToNat (clampedLo w δ c) = bitsToNat c - δ :=
  bitsToNat_natToBits (lt_of_le_of_lt (Nat.sub_le _ _) (bitsToNat_lt_two_pow c))

/-- Exact decoding of `clampedHi`. -/
theorem bitsToNat_clampedHi (w δ : ℕ) (c : Fin w → Bool) :
    bitsToNat (clampedHi w δ c) = min (2 ^ w - 1) (bitsToNat c + δ) :=
  bitsToNat_natToBits (lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (by positivity) Nat.one_pos))

/-- **Exact clamped-interval equivalence (zero wraparound)**: `y` lies in the closed unsigned
`w`-bit interval `[clampedLo w δ c, clampedHi w δ c]` iff `|bitsToNat y - bitsToNat c| ≤ δ`. -/
theorem mem_clampedInterval_iff (w δ : ℕ) (c y : Fin w → Bool) :
    (bitLe (clampedLo w δ c) y = true ∧ bitLe y (clampedHi w δ c) = true) ↔
      |(bitsToNat y : ℤ) - (bitsToNat c : ℤ)| ≤ (δ : ℤ) := by
  rw [bitLe_eq_true_iff_bitsToNat_le, bitLe_eq_true_iff_bitsToNat_le,
    bitsToNat_clampedLo, bitsToNat_clampedHi]
  have hy : bitsToNat y ≤ 2 ^ w - 1 := Nat.le_sub_one_of_lt (bitsToNat_lt_two_pow y)
  rw [le_min_iff, abs_le]
  omega

/-- Unsigned `w`-bit `d`-dimensional `L_∞` ball membership predicate. -/
@[expose] def ballLinfBits {d w : ℕ} (δ : ℕ) (x y : Fin d → Fin w → Bool) : Prop :=
  ∀ r : Fin d, |(bitsToNat (y r) : ℤ) - (bitsToNat (x r) : ℤ)| ≤ (δ : ℤ)

end ClampedIntervals

/-! ### 2. `SuccinctBallDIFKey`, generation, evaluation, correctness, and key size -/

section SuccinctBallDIFCore

/-- A succinct two-party FSS key for a `d`-dimensional `w`-bit `L_∞` ball: `d` per-coordinate DIF
keys plus per-coordinate additive offset masks (zero for Party 1). -/
structure SuccinctBallDIFKey (d w : ℕ) (G : Type*) where
  /-- Per-coordinate distributed interval function keys. -/
  coordKeys : Fin d → DIFKey w G
  /-- Per-coordinate outside-branch additive offsets (zero for Party 1). -/
  offsets : Fin d → G

/-- Deterministic additive `d`-sharing of `v` using `s` (valid for `d > 0`). -/
@[expose] def additiveShares {G : Type*} [AddCommGroup G] {d : ℕ} (hd : 0 < d) (v : G)
    (s : Fin d → G) : Fin d → G :=
  Function.update s ⟨0, hd⟩ (v - ∑ r ∈ Finset.univ.erase ⟨0, hd⟩, s r)

/-- The additive shares always sum to `v`. -/
theorem sum_additiveShares {G : Type*} [AddCommGroup G] {d : ℕ} (hd : 0 < d) (v : G)
    (s : Fin d → G) :
    ∑ r : Fin d, additiveShares hd v s r = v := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨0, hd⟩)]
  have herase : ∑ r ∈ Finset.univ.erase ⟨0, hd⟩, additiveShares hd v s r =
      ∑ r ∈ Finset.univ.erase ⟨0, hd⟩, s r :=
    Finset.sum_congr rfl fun r hr ↦ Function.update_of_ne (Finset.mem_erase.mp hr).1 _ _
  rw [herase, additiveShares, Function.update_self, sub_add_cancel]

/-- Generate `d` independent two-party DIF key pairs for intervals `[lo r, hi r]` with payloads
`β r`. -/
noncomputable def difGenTuple {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (conv convLeaf : List Bool → G) (lam m w : ℕ) :
    (d : ℕ) → (Fin d → Fin w → Bool) → (Fin d → Fin w → Bool) → (Fin d → G) →
      ProbComp ((Fin d → DIFKey w G) × (Fin d → DIFKey w G))
  | 0, _, _, _ => pure (Fin.elim0, Fin.elim0)
  | d + 1, lo, hi, β => do
    let k ← difGen prg conv convLeaf lam m w (lo 0) (hi 0) (β 0)
    let ks ← difGenTuple prg conv convLeaf lam m w d (Fin.tail lo) (Fin.tail hi) (Fin.tail β)
    pure (Fin.cons k.1 ks.1, Fin.cons k.2 ks.2)

/-- Every key tuple in the support of `difGenTuple` satisfies coordinate-wise DIF correctness. -/
theorem difGenTuple_support_spec {G : Type} [AddCommGroup G] (prg : List Bool → List Bool)
    (conv convLeaf : List Bool → G) (lam m w : ℕ) :
    ∀ (d : ℕ) (lo hi : Fin d → Fin w → Bool) (β : Fin d → G)
      {ks₀ ks₁ : Fin d → DIFKey w G},
      (ks₀, ks₁) ∈ (ProbComp.eval (difGenTuple prg conv convLeaf lam m w d lo hi β)).support →
      ∀ (r : Fin d) (yr : Fin w → Bool),
        difEval prg conv convLeaf lam m (ks₀ r) yr + difEval prg conv convLeaf lam m (ks₁ r) yr =
          intervalFn (lo r) (hi r) (β r) yr
  | 0, _, _, _, _, _, _, r, _ => r.elim0
  | d + 1, lo, hi, β, ks₀, ks₁, hsupp, r, yr => by
    simp only [difGenTuple, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind,
      PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff, Prod.mk.injEq, exists_prop] at hsupp
    obtain ⟨⟨k₀, k₁⟩, hk, ⟨t₀, t₁⟩, ht, rfl, rfl⟩ := hsupp
    refine Fin.cases ?_ (fun r' ↦ ?_) r
    · simpa using difEval_add_eq_intervalFn prg conv convLeaf lam m w (lo 0) (hi 0) (β 0) hk yr
    · simpa only [Fin.cons_succ, Fin.tail] using
        difGenTuple_support_spec prg conv convLeaf lam m w d
          (Fin.tail lo) (Fin.tail hi) (Fin.tail β) ht r' yr

/-- **Succinct `d`-dimensional `L_∞` ball FSS key generator**: splits payload `v` additively as
`∑_r v_r = v`, samples independent outside masks `u_r`, and runs `difGen` on each clamped 1D
interval `[clampedLo w δ (x r), clampedHi w δ (x r)]` with payload `v_r - u_r`. -/
noncomputable def succinctBallDIFGen {G : Type} [AddCommGroup G] [Fintype G]
    (prg : List Bool → List Bool) (conv convLeaf : List Bool → G) (lam m w : ℕ)
    {d : ℕ} (hd : 0 < d) (x : Fin d → Fin w → Bool) (δ : ℕ) (v : G) :
    ProbComp (SuccinctBallDIFKey d w G × SuccinctBallDIFKey d w G) := do
  let s ← ProbComp.uniform (Fin d → G)
  let u ← ProbComp.uniform (Fin d → G)
  let vShares := additiveShares hd v s
  let ks ← difGenTuple prg conv convLeaf lam m w d
    (fun r ↦ clampedLo w δ (x r)) (fun r ↦ clampedHi w δ (x r)) (fun r ↦ vShares r - u r)
  pure (⟨ks.1, u⟩, ⟨ks.2, fun _ ↦ 0⟩)

/-- Evaluate a `SuccinctBallDIFKey` at a `d`-dimensional `w`-bit point `y`. -/
@[expose] def succinctBallDIFEval {G : Type*} [AddCommGroup G] (prg : List Bool → List Bool)
    (conv convLeaf : List Bool → G) (lam m : ℕ) {d w : ℕ}
    (key : SuccinctBallDIFKey d w G) (y : Fin d → Fin w → Bool) : G :=
  ∑ r : Fin d, (difEval prg conv convLeaf lam m (key.coordKeys r) (y r) + key.offsets r)

/-- **Exact inside-ball correctness of `succinctBallDIF`**: for every supported key pair `(K₀, K₁)`
and every `y ∈ ballLinfBits δ x`, `succinctBallDIFEval K₀ y + succinctBallDIFEval K₁ y = v`. -/
theorem succinctBallDIF_eval_add_eq {G : Type} [AddCommGroup G] [Fintype G]
    (prg : List Bool → List Bool) (conv convLeaf : List Bool → G) (lam m w : ℕ)
    {d : ℕ} (hd : 0 < d) (x : Fin d → Fin w → Bool) (δ : ℕ) (v : G)
    {K₀ K₁ : SuccinctBallDIFKey d w G}
    (hK : (K₀, K₁) ∈
      (ProbComp.eval (succinctBallDIFGen prg conv convLeaf lam m w hd x δ v)).support)
    {y : Fin d → Fin w → Bool} (hy : ballLinfBits δ x y) :
    succinctBallDIFEval prg conv convLeaf lam m K₀ y +
      succinctBallDIFEval prg conv convLeaf lam m K₁ y = v := by
  simp only [succinctBallDIFGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind,
    PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff, Prod.mk.injEq, exists_prop] at hK
  obtain ⟨s, -, u, -, ⟨ks₀, ks₁⟩, hks, rfl, rfl⟩ := hK
  have hcoord := difGenTuple_support_spec prg conv convLeaf lam m w d _ _ _ hks
  simp only [succinctBallDIFEval, ← Finset.sum_add_distrib]
  have hsum : ∀ r : Fin d,
      (difEval prg conv convLeaf lam m (ks₀ r) (y r) + u r) +
        (difEval prg conv convLeaf lam m (ks₁ r) (y r) + 0) =
      additiveShares hd v s r := fun r ↦ by
    have hin := (mem_clampedInterval_iff w δ (x r) (y r)).mpr (hy r)
    have hr := hcoord r (y r)
    simp only [intervalFn_apply, hin.1, hin.2, Bool.and_self, ↓reduceIte] at hr
    calc (difEval prg conv convLeaf lam m (ks₀ r) (y r) + u r) +
            (difEval prg conv convLeaf lam m (ks₁ r) (y r) + 0)
        = (difEval prg conv convLeaf lam m (ks₀ r) (y r) +
            difEval prg conv convLeaf lam m (ks₁ r) (y r)) + u r := by abel
      _ = (additiveShares hd v s r - u r) + u r := by rw [hr]
      _ = additiveShares hd v s r := sub_add_cancel _ _
  simp only [hsum]
  exact sum_additiveShares hd v s

private theorem eq_uniformOfFintype_of_map_add_ball {G : Type*} [AddGroup G] [Fintype G]
    [Nonempty G] (D : PMF G) (hD : ∀ t : G, D.map (· + t) = D) :
    D = PMF.uniformOfFintype G := by
  have hconst : ∀ x : G, D x = D 0 := fun x ↦ by
    have h := congrArg (fun q : PMF G ↦ q x) (hD x)
    rw [← h, show (· + x) = (Equiv.addRight x : G → G) from rfl, PMF.map_equiv_apply]
    simp
  have hsum : ∑ x : G, D x = 1 := by rw [← D.tsum_coe, tsum_fintype]
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  ext x
  rw [hconst, PMF.uniformOfFintype_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

private theorem succinctBallDIF_collapse_sum {G : Type} [AddCommGroup G]
    (prg : List Bool → List Bool) (conv convLeaf : List Bool → G) (lam m w : ℕ)
    {d : ℕ} (hd : 0 < d) (x : Fin d → Fin w → Bool) (δ : ℕ) (v : G)
    (y : Fin d → Fin w → Bool) (s u : Fin d → G) :
    (ProbComp.eval (difGenTuple prg conv convLeaf lam m w d
        (fun r ↦ clampedLo w δ (x r)) (fun r ↦ clampedHi w δ (x r))
        (fun r ↦ additiveShares hd v s r - u r))).map
      (fun ks ↦ succinctBallDIFEval prg conv convLeaf lam m ⟨ks.1, u⟩ y +
        succinctBallDIFEval prg conv convLeaf lam m ⟨ks.2, fun _ ↦ 0⟩ y) =
    PMF.pure (∑ r : Fin d,
      if bitLe (clampedLo w δ (x r)) (y r) && bitLe (y r) (clampedHi w δ (x r))
        then additiveShares hd v s r else u r) := by
  refine (Cslib.Probability.PMF.map_congr_on_support _ _
    (fun _ ↦ ∑ r : Fin d,
      if bitLe (clampedLo w δ (x r)) (y r) && bitLe (y r) (clampedHi w δ (x r))
        then additiveShares hd v s r else u r)
    fun ks hks ↦ ?_).trans (PMF.map_const _ _)
  have hcoord := difGenTuple_support_spec prg conv convLeaf lam m w d _ _ _ hks
  simp only [succinctBallDIFEval, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr := hcoord r (y r)
  calc (difEval prg conv convLeaf lam m (ks.1 r) (y r) + u r) +
          (difEval prg conv convLeaf lam m (ks.2 r) (y r) + 0)
      = (difEval prg conv convLeaf lam m (ks.1 r) (y r) +
          difEval prg conv convLeaf lam m (ks.2 r) (y r)) + u r := by abel
    _ = intervalFn (clampedLo w δ (x r)) (clampedHi w δ (x r))
          (additiveShares hd v s r - u r) (y r) + u r := by rw [hr]
    _ = if bitLe (clampedLo w δ (x r)) (y r) && bitLe (y r) (clampedHi w δ (x r))
          then additiveShares hd v s r else u r := by
        rw [intervalFn_apply]
        cases bitLe (clampedLo w δ (x r)) (y r) && bitLe (y r) (clampedHi w δ (x r)) <;> simp

private theorem succinctBallDIF_unif_offset {G : Type} [AddCommGroup G] [Fintype G]
    {d : ℕ} (inR : Fin d → Bool) (a : Fin d → G) {rStar : Fin d} (hrStar : inR rStar = false) :
    (PMF.uniformOfFintype (Fin d → G)).map
        (fun u ↦ ∑ r : Fin d, if inR r then a r else u r) =
      PMF.uniformOfFintype G := by
  classical
  apply eq_uniformOfFintype_of_map_add_ball
  intro t
  rw [PMF.map_comp]
  conv_rhs =>
    rw [← PMF.uniformOfFintype_map_equiv (Equiv.addRight (Pi.single (M := fun _ ↦ G) rStar t)),
      PMF.map_comp]
  congr 1
  funext u
  simp only [Function.comp_apply, Equiv.coe_addRight]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rStar),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ rStar)]
  have herase : ∑ r ∈ Finset.univ.erase rStar,
        (if inR r then a r else (u + Pi.single (M := fun _ ↦ G) rStar t) r) =
      ∑ r ∈ Finset.univ.erase rStar, if inR r then a r else u r :=
    Finset.sum_congr rfl fun r hr ↦ by
      simp [Pi.single_eq_of_ne (Finset.mem_erase.mp hr).1]
  rw [herase]
  simp only [hrStar, Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.single_eq_same]
  abel

/-- **Exact outside-ball uniformity of `succinctBallDIF`**: for every `y ∉ ballLinfBits δ x`
(whether one coordinate misses or all `d` coordinates miss), the reconstructed sum
`succinctBallDIFEval K₀ y + succinctBallDIFEval K₁ y` is exactly `PMF.uniformOfFintype G`,
completely independent of the payload `v`. -/
theorem succinctBallDIF_outOfBall_uniform {G : Type} [AddCommGroup G] [Fintype G]
    (prg : List Bool → List Bool) (conv convLeaf : List Bool → G) (lam m w : ℕ)
    {d : ℕ} (hd : 0 < d) (x : Fin d → Fin w → Bool) (δ : ℕ) (v : G)
    {y : Fin d → Fin w → Bool} (hy : ¬ ballLinfBits δ x y) :
    (ProbComp.eval (succinctBallDIFGen prg conv convLeaf lam m w hd x δ v)).map
        (fun p ↦ succinctBallDIFEval prg conv convLeaf lam m p.1 y +
          succinctBallDIFEval prg conv convLeaf lam m p.2 y) =
      PMF.uniformOfFintype G := by
  have ⟨rStar, hrStar⟩ :
      ∃ r : Fin d, ¬ |(bitsToNat (y r) : ℤ) - (bitsToNat (x r) : ℤ)| ≤ (δ : ℤ) :=
    not_forall.mp hy
  let inR : Fin d → Bool :=
    fun r ↦ bitLe (clampedLo w δ (x r)) (y r) && bitLe (y r) (clampedHi w δ (x r))
  have hrStarFalse : inR rStar = false := by
    cases h : inR rStar
    · rfl
    · simp only [inR, Bool.and_eq_true] at h
      exact absurd ((mem_clampedInterval_iff w δ (x rStar) (y rStar)).mp h) hrStar
  simp only [succinctBallDIFGen, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
    PMF.map_bind, PMF.pure_map]
  have hinner : ∀ s : Fin d → G,
      ((PMF.uniformOfFintype (Fin d → G)).bind fun u ↦
        (ProbComp.eval (difGenTuple prg conv convLeaf lam m w d
          (fun r ↦ clampedLo w δ (x r)) (fun r ↦ clampedHi w δ (x r))
          (fun r ↦ additiveShares hd v s r - u r))).bind fun ks ↦
          PMF.pure (succinctBallDIFEval prg conv convLeaf lam m ⟨ks.1, u⟩ y +
            succinctBallDIFEval prg conv convLeaf lam m ⟨ks.2, fun _ ↦ 0⟩ y)) =
      PMF.uniformOfFintype G := fun s ↦ by
    have hstep : (fun u ↦ (ProbComp.eval (difGenTuple prg conv convLeaf lam m w d
          (fun r ↦ clampedLo w δ (x r)) (fun r ↦ clampedHi w δ (x r))
          (fun r ↦ additiveShares hd v s r - u r))).bind fun ks ↦
            PMF.pure (succinctBallDIFEval prg conv convLeaf lam m ⟨ks.1, u⟩ y +
              succinctBallDIFEval prg conv convLeaf lam m ⟨ks.2, fun _ ↦ 0⟩ y)) =
        fun u ↦ PMF.pure (∑ r : Fin d, if inR r then additiveShares hd v s r else u r) :=
      funext (succinctBallDIF_collapse_sum prg conv convLeaf lam m w hd x δ v y s)
    rw [hstep]
    exact succinctBallDIF_unif_offset inR (additiveShares hd v s) hrStarFalse
  simp only [hinner, PMF.bind_const]

/-- Flat wire encoding of a `d`-tuple of `ZMod (2 ^ m)` DIF keys. -/
@[expose] def encodeBallDIFKeys (m w : ℕ) :
    (d : ℕ) → (Fin d → DIFKey w (ZMod (2 ^ m))) → List Bool
  | 0, _ => []
  | d + 1, ks => encodeDIFKey m (ks 0) ++ encodeBallDIFKeys m w d (Fin.tail ks)

/-- `ZMod (2 ^ m)` instantiation of `succinctBallDIFGen` using `bitsToZModPow2 m`. -/
noncomputable def succinctBallDIFGenZMod (G : List Bool → List Bool) (lam m w : ℕ)
    {d : ℕ} (hd : 0 < d) (x : Fin d → Fin w → Bool) (δ : ℕ) (v : ZMod (2 ^ m)) :
    ProbComp (SuccinctBallDIFKey d w (ZMod (2 ^ m)) × SuccinctBallDIFKey d w (ZMod (2 ^ m))) :=
  succinctBallDIFGen G (bitsToZModPow2 m) (bitsToZModPow2 m) lam m w hd x δ v

private theorem length_encodeBallDIFKeys_of_support {G : List Bool → List Bool} {lam m w : ℕ} :
    ∀ {d : ℕ} {lo hi : Fin d → Fin w → Bool} {β : Fin d → ZMod (2 ^ m)}
      {ks₀ ks₁ : Fin d → DIFKey w (ZMod (2 ^ m))},
      (ks₀, ks₁) ∈ (ProbComp.eval
        (difGenTuple G (bitsToZModPow2 m) (bitsToZModPow2 m) lam m w d lo hi β)).support →
      (encodeBallDIFKeys m w d ks₁).length =
        d * (2 * ((w + 1) * lam + (w + 1) * m + 2 * w + 1))
  | 0, _, _, _, _, _, _ => by simp [encodeBallDIFKeys]
  | d + 1, lo, hi, β, ks₀, ks₁, hsupp => by
    simp only [difGenTuple, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind,
      PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff, Prod.mk.injEq, exists_prop] at hsupp
    obtain ⟨⟨k₀, k₁⟩, hk, ⟨t₀, t₁⟩, ht, rfl, rfl⟩ := hsupp
    rw [← difGenZMod_eq] at hk
    have h0 := difKey_bitLength_eq (G := G) (lam := lam) (m := m) (d := w) hk true
    simp only [↓reduceIte, encDIFKey_apply] at h0
    have htl := length_encodeBallDIFKeys_of_support ht
    simp only [encodeBallDIFKeys, Fin.cons_zero, Fin.tail_cons, List.length_append, h0, htl]
    ring

/-- **Exact wire length of `succinctBallDIF` (independent of `δ`)**: Party 1's encoded key has
exact length `d * (2 * ((w + 1) * lam + (w + 1) * m + 2 * w + 1))` bits — `O(d * w * (λ + m))`,
completely independent of the ball radius `δ`! -/
theorem succinctBallDIF_keySize_eq {G : List Bool → List Bool} {lam m w d : ℕ} {hd : 0 < d}
    {x : Fin d → Fin w → Bool} {δ : ℕ} {v : ZMod (2 ^ m)}
    {K₀ K₁ : SuccinctBallDIFKey d w (ZMod (2 ^ m))}
    (hK : (K₀, K₁) ∈ (ProbComp.eval (succinctBallDIFGenZMod G lam m w hd x δ v)).support) :
    (encodeBallDIFKeys m w d K₁.coordKeys).length =
      d * (2 * ((w + 1) * lam + (w + 1) * m + 2 * w + 1)) := by
  simp only [succinctBallDIFGenZMod, succinctBallDIFGen, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.support_bind, PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff, Prod.mk.injEq,
    exists_prop] at hK
  obtain ⟨_, -, _, -, ⟨ks₀, ks₁⟩, hks, rfl, rfl⟩ := hK
  exact length_encodeBallDIFKeys_of_support hks

end SuccinctBallDIFCore

/-! ### 3. Computational PRG key privacy via `DCFPrivacy` -/

section SuccinctBallDIFPrivacy

private noncomputable def sampleRealDCFWord (G : List Bool → List Bool) (m w : ℕ)
    (α : Fin w → Bool) (β_lt β_eq : ZMod (2 ^ m)) (lam : ℕ) : ProbComp (List Bool) := do
  let s ← BitString.sampleList lam
  let s' ← BitString.sampleList lam
  pure (s ++ true :: dcfTailWordB G lam m true β_lt β_eq w α (s, true) s' 0)

private noncomputable def sampleRealDIFWord (G : List Bool → List Bool) (m w : ℕ)
    (a b : Fin w → Bool) (β : ZMod (2 ^ m)) (lam : ℕ) : ProbComp (List Bool) := do
  let β' : ZMod (2 ^ m) := if bitLe a b then β else 0
  let wHi ← sampleRealDCFWord G m w b β' β' lam
  let wLo ← sampleRealDCFWord G m w a β' 0 lam
  pure (wHi ++ wLo)

private theorem eval_sampleRealDIFWord (G : List Bool → List Bool) (m w : ℕ)
    (a b : Fin w → Bool) (β : ZMod (2 ^ m)) (lam : ℕ) :
    ProbComp.eval (sampleRealDIFWord G m w a b β lam) =
      (ProbComp.eval (difGenZMod G lam m w a b β)).map fun p ↦ encodeDIFKey m p.2 := by
  have h1 := map_eval_difGenZMod G lam m w a b β true
  dsimp only at h1
  rw [map_eval_dcfGenAuxZMod, map_eval_dcfGenAuxZMod] at h1
  simp only [↓reduceIte, encDIFKey_apply] at h1
  rw [h1]
  simp only [sampleRealDIFWord, sampleRealDCFWord, ProbComp.eval_bind, BitString.eval_sampleList,
    ProbComp.eval_pure, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private noncomputable def sampleRealBallDIFWord (G : List Bool → List Bool) (m w : ℕ) :
    (d : ℕ) → (Fin d → Fin w → Bool) → (Fin d → Fin w → Bool) → (Fin d → ZMod (2 ^ m)) →
      ℕ → ProbComp (List Bool)
  | 0, _, _, _, _ => pure []
  | d + 1, lo, hi, β, lam => do
    let head ← sampleRealDIFWord G m w (lo 0) (hi 0) (β 0) lam
    let tail ← sampleRealBallDIFWord G m w d (Fin.tail lo) (Fin.tail hi) (Fin.tail β) lam
    pure (head ++ tail)

private theorem eval_sampleRealBallDIFWord (G : List Bool → List Bool) (m w : ℕ) :
    ∀ (d : ℕ) (lo hi : Fin d → Fin w → Bool) (β : Fin d → ZMod (2 ^ m)) (lam : ℕ),
      ProbComp.eval (sampleRealBallDIFWord G m w d lo hi β lam) =
        (ProbComp.eval (difGenTuple G (bitsToZModPow2 m) (bitsToZModPow2 m) lam m w d lo hi β)).map
          fun p ↦ encodeBallDIFKeys m w d p.2
  | 0, _, _, _, _ => by simp [sampleRealBallDIFWord, difGenTuple, encodeBallDIFKeys]
  | d + 1, lo, hi, β, lam => by
    simp only [sampleRealBallDIFWord, difGenTuple, ProbComp.eval_bind, ProbComp.eval_pure,
      eval_sampleRealDIFWord, eval_sampleRealBallDIFWord G m w d (Fin.tail lo) (Fin.tail hi)
        (Fin.tail β) lam, PMF.map_bind, PMF.pure_map, encodeBallDIFKeys, Fin.cons_zero,
      Fin.tail_cons, difGenZMod_eq]
    simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

/-- `(x, δ, v)`-independent PPT simulator for Party 1's encoded `SuccinctBallDIFKey`: generates `d`
independent dummy DIF keys on `[0, 0]` with payload `0`. -/
noncomputable def succinctBallDIFSim (G : List Bool → List Bool) (m w d lam : ℕ) :
    ProbComp (List Bool) :=
  sampleRealBallDIFWord G m w d (fun _ _ ↦ false) (fun _ _ ↦ false) (fun _ ↦ 0) lam

private theorem isPPTOn_sampleRealDCFWord {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) (m w : ℕ) (α : Fin w → Bool)
    (β_lt β_eq : ZMod (2 ^ m)) {γ : Type} {enc : γ ↪ List Bool} {N : γ → ℕ}
    (hN : ComputableInPolyTime N enc encUnary) :
    IsPPTOn enc encBits (fun x ↦ sampleRealDCFWord G m w α β_lt β_eq (N x)) := by
  simp only [sampleRealDCFWord]
  have hN1 : ComputableInPolyTime (fun p : γ × List Bool ↦ N p.1)
      (encPair enc encBits) encUnary := hN.comp (by fun_prop)
  have hN2 : ComputableInPolyTime (fun p : (γ × List Bool) × List Bool ↦ N p.1.1)
      (encPair (encPair enc encBits) encBits) encUnary := hN1.comp (by fun_prop)
  have hS : ComputableInPolyTime (fun p : (γ × List Bool) × List Bool ↦ (p.1.2, true))
      (encPair (encPair enc encBits) encBits) (encPair encBits encBool) := by fun_prop
  have hSo : ComputableInPolyTime (fun p : (γ × List Bool) × List Bool ↦ p.2)
      (encPair (encPair enc encBits) encBits) encBits := by fun_prop
  have hV : ComputableInPolyTime (fun _ : (γ × List Bool) × List Bool ↦ (0 : ZMod (2 ^ m)))
      (encPair (encPair enc encBits) encBits) (encZModPow2 m) := ComputableInPolyTime.const 0
  have htail := polyTime_dcfTailWordB hG m true β_lt β_eq w α hN2 hS hSo hV
  have hbody : ComputableInPolyTime
      (fun p : (γ × List Bool) × List Bool ↦
        p.1.2 ++ true :: dcfTailWordB G (N p.1.1) m true β_lt β_eq w α (p.1.2, true) p.2 0)
      (encPair (encPair enc encBits) encBits) encBits := by fun_prop
  exact (ComputableInPolyTime.sampleList hN).bind_with
    ((ComputableInPolyTime.sampleList hN1).bind_with hbody.isPPTOn)

private theorem isPPTOn_sampleRealDIFWord {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) (m w : ℕ)
    (a b : Fin w → Bool) (β : ZMod (2 ^ m)) {γ : Type} {enc : γ ↪ List Bool} {N : γ → ℕ}
    (hN : ComputableInPolyTime N enc encUnary) :
    IsPPTOn enc encBits (fun x ↦ sampleRealDIFWord G m w a b β (N x)) := by
  simp only [sampleRealDIFWord]
  set β' : ZMod (2 ^ m) := if bitLe a b then β else 0
  have hN1 : ComputableInPolyTime (fun p : γ × List Bool ↦ N p.1)
      (encPair enc encBits) encUnary := hN.comp (by fun_prop)
  have hHi := isPPTOn_sampleRealDCFWord hG m w b β' β' hN
  have hLo := isPPTOn_sampleRealDCFWord hG m w a β' 0 hN1
  have hcat : ComputableInPolyTime (fun p : (γ × List Bool) × List Bool ↦ p.1.2 ++ p.2)
      (encPair (encPair enc encBits) encBits) encBits := by fun_prop
  exact hHi.bind_with (hLo.bind_with hcat.isPPTOn)

private theorem isPPTOn_sampleRealBallDIFWord {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) (m w : ℕ) :
    ∀ (d : ℕ) (lo hi : Fin d → Fin w → Bool) (β : Fin d → ZMod (2 ^ m))
      {γ : Type} {enc : γ ↪ List Bool} {N : γ → ℕ},
      ComputableInPolyTime N enc encUnary →
      IsPPTOn enc encBits (fun x ↦ sampleRealBallDIFWord G m w d lo hi β (N x))
  | 0, _, _, _, _, _, _, _ => by
    simp only [sampleRealBallDIFWord]
    exact (ComputableInPolyTime.const ([] : List Bool)).isPPTOn
  | d + 1, lo, hi, β, γ, enc, N, hN => by
    simp only [sampleRealBallDIFWord]
    have hN1 : ComputableInPolyTime (fun p : γ × List Bool ↦ N p.1)
        (encPair enc encBits) encUnary := hN.comp (by fun_prop)
    have hHead := isPPTOn_sampleRealDIFWord hG m w (lo 0) (hi 0) (β 0) hN
    have hTail := isPPTOn_sampleRealBallDIFWord hG m w d
      (Fin.tail lo) (Fin.tail hi) (Fin.tail β) hN1
    have hcat : ComputableInPolyTime (fun p : (γ × List Bool) × List Bool ↦ p.1.2 ++ p.2)
        (encPair (encPair enc encBits) encBits) encBits := by fun_prop
    exact hHead.bind_with (hTail.bind_with hcat.isPPTOn)

private theorem ci_congr {X X' Y Y' : ℕ → PMF (List Bool)} (hX : ∀ n, X n = X' n)
    (hY : ∀ n, Y n = Y' n) (h : ComputationallyIndistinguishable X Y) :
    ComputationallyIndistinguishable X' Y' := by
  rwa [← funext hX, ← funext hY]

private theorem isPPT_postAppendBall {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) (m w d : ℕ)
    (lo hi : Fin d → Fin w → Bool) (β : Fin d → ZMod (2 ^ m)) :
    IsPPT encBits (fun lam wHead ↦ do
      let wTail ← sampleRealBallDIFWord G m w d lo hi β lam
      pure (wHead ++ wTail)) := by
  have hfst : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.1)
      (encPair encUnary encBits) encUnary := ComputableInPolyTime.fst _ _
  have hcat : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ p.1.2 ++ p.2)
      (encPair (encPair encUnary encBits) encBits) encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.fst _ _).snd'
      (ComputableInPolyTime.snd _ _)
  exact IsPPTOn.isPPT
    ((isPPTOn_sampleRealBallDIFWord hG m w d lo hi β hfst).bind_with hcat.isPPTOn)

private theorem isPPT_postPrependDummy {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) (m w : ℕ) :
    IsPPT encBits (fun lam wTail ↦ do
      let wHead ← sampleRealDIFWord G m w (fun _ ↦ false) (fun _ ↦ false) 0 lam
      pure (wHead ++ wTail)) := by
  have hfst : ComputableInPolyTime (fun p : ℕ × List Bool ↦ p.1)
      (encPair encUnary encBits) encUnary := ComputableInPolyTime.fst _ _
  have hcat : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool ↦ p.2 ++ p.1.2)
      (encPair (encPair encUnary encBits) encBits) encBits :=
    ComputableInPolyTime.bitsAppend (ComputableInPolyTime.snd _ _)
      (ComputableInPolyTime.fst _ _).snd'
  exact IsPPTOn.isPPT
    ((isPPTOn_sampleRealDIFWord hG m w (fun _ ↦ false) (fun _ ↦ false) 0 hfst).bind_with
      hcat.isPPTOn)

private theorem difGenTuple_indistinguishable_sim {G : List Bool → List Bool} {m w : ℕ}
    (hG : PseudorandomGenerator G (fun lam ↦ 2 * lam + 2 * m + 2)) :
    ∀ (d : ℕ) (lo hi : Fin d → Fin w → Bool) (β : Fin d → ZMod (2 ^ m)),
      ComputationallyIndistinguishable
        (fun lam ↦ (ProbComp.eval
          (difGenTuple G (bitsToZModPow2 m) (bitsToZModPow2 m) lam m w d lo hi β)).map
          fun p ↦ encodeBallDIFKeys m w d p.2)
        (fun lam ↦ ProbComp.eval (succinctBallDIFSim G m w d lam))
  | 0, _, _, _ => by
    refine ci_congr (fun _ ↦ by simp [difGenTuple, encodeBallDIFKeys])
      (fun _ ↦ by simp [succinctBallDIFSim, sampleRealBallDIFWord])
      (ComputationallyIndistinguishable.refl (fun _ ↦ PMF.pure []))
  | d + 1, lo, hi, β => by
    let postTail : ℕ → List Bool → ProbComp (List Bool) := fun lam wHead ↦ do
      let wTail ← sampleRealBallDIFWord G m w d (Fin.tail lo) (Fin.tail hi) (Fin.tail β) lam
      pure (wHead ++ wTail)
    let postHead : ℕ → List Bool → ProbComp (List Bool) := fun lam wTail ↦ do
      let wHead ← sampleRealDIFWord G m w (fun _ ↦ false) (fun _ ↦ false) 0 lam
      pure (wHead ++ wTail)
    have h1 := (dif_keys_indistinguishable hG w true (lo 0) (hi 0)
      (fun _ ↦ false) (fun _ ↦ false) (β 0) 0).bind
      (isPPT_postAppendBall hG.polyTime m w d (Fin.tail lo) (Fin.tail hi) (Fin.tail β))
    have h2 := (difGenTuple_indistinguishable_sim hG d
      (Fin.tail lo) (Fin.tail hi) (Fin.tail β)).bind (isPPT_postPrependDummy hG.polyTime m w)
    have hreal : ∀ lam,
        ((ProbComp.eval (difGenZMod G lam m w (lo 0) (hi 0) (β 0))).map
            (fun p ↦ encDIFKey w m (if true then p.2 else p.1))).bind
            (fun wHead ↦ ProbComp.eval (postTail lam wHead)) =
        (ProbComp.eval (difGenTuple G (bitsToZModPow2 m) (bitsToZModPow2 m) lam m w (d + 1)
            lo hi β)).map fun p ↦ encodeBallDIFKeys m w (d + 1) p.2 := fun lam ↦ by
      rw [← eval_sampleRealBallDIFWord]
      simp only [sampleRealBallDIFWord, postTail, ProbComp.eval_bind, ProbComp.eval_pure,
        eval_sampleRealDIFWord, ↓reduceIte, encDIFKey_apply]
    have hmid : ∀ lam,
        ((ProbComp.eval (difGenZMod G lam m w (fun _ ↦ false) (fun _ ↦ false) 0)).map
            (fun p ↦ encDIFKey w m (if true then p.2 else p.1))).bind
            (fun wHead ↦ ProbComp.eval (postTail lam wHead)) =
        ((ProbComp.eval (difGenTuple G (bitsToZModPow2 m) (bitsToZModPow2 m) lam m w d
            (Fin.tail lo) (Fin.tail hi) (Fin.tail β))).map
            fun p ↦ encodeBallDIFKeys m w d p.2).bind
            (fun wTail ↦ ProbComp.eval (postHead lam wTail)) := fun lam ↦ by
      simp only [postTail, postHead, ProbComp.eval_bind, ProbComp.eval_pure,
        eval_sampleRealBallDIFWord, eval_sampleRealDIFWord, ↓reduceIte, encDIFKey_apply]
      exact PMF.bind_comm _ _ _
    have hideal : ∀ lam,
        (ProbComp.eval (succinctBallDIFSim G m w d lam)).bind
            (fun wTail ↦ ProbComp.eval (postHead lam wTail)) =
        ProbComp.eval (succinctBallDIFSim G m w (d + 1) lam) := fun lam ↦ by
      simp only [postHead, succinctBallDIFSim, sampleRealBallDIFWord, ProbComp.eval_bind,
        ProbComp.eval_pure]
      exact PMF.bind_comm _ _ _
    exact (ci_congr hreal hmid h1).trans (ci_congr (fun _ ↦ rfl) hideal h2)

private theorem ci_bind_left {ι : Type*} [Finite ι] (p : PMF ι)
    {X Y : ι → ℕ → PMF (List Bool)}
    (h : ∀ i, ComputationallyIndistinguishable (X i) (Y i)) :
    ComputationallyIndistinguishable
      (fun n ↦ p.bind fun i ↦ X i n) (fun n ↦ p.bind fun i ↦ Y i n) := by
  have : Fintype ι := Fintype.ofFinite ι
  intro adv hadv
  refine negligible_of_le (Negligible.sum Finset.univ fun i _ ↦ h i adv hadv) fun n ↦ ?_
  have hX : distinguishingGame (p.bind fun i ↦ X i n) (adv n) =
      p.bind fun i ↦ distinguishingGame (X i n) (adv n) := by
    simp only [distinguishingGame_eq_bind]
    exact PMF.bind_bind p (fun i ↦ X i n) (fun word ↦ (adv n word).eval)
  have hY : distinguishingGame (p.bind fun i ↦ Y i n) (adv n) =
      p.bind fun i ↦ distinguishingGame (Y i n) (adv n) := by
    simp only [distinguishingGame_eq_bind]
    exact PMF.bind_bind p (fun i ↦ Y i n) (fun word ↦ (adv n word).eval)
  simp only [hX, hY, Finset.sum_apply]
  exact Game.advantage_bind_le_nnreal p (fun i ↦ distinguishingGame (X i n) (adv n))
    (fun i ↦ distinguishingGame (Y i n) (adv n))
    fun i ↦ Finset.single_le_sum
      (f := fun j ↦ (distinguishingGame (X j n) (adv n)).advantage
        (distinguishingGame (Y j n) (adv n)))
      (fun _ _ ↦ bot_le) (Finset.mem_univ i)

/-- **Computational key privacy of `succinctBallDIF`**: under a PRG
`G : {0,1}^λ → {0,1}^{2λ+2m+2}`, Party 1's full encoded `SuccinctBallDIFKey` (`d` DIF keys,
since its offsets are identically `0`) is computationally indistinguishable from the
`(x, δ, v)`-independent PPT simulator `succinctBallDIFSim G m w d`, hiding ball center `x`,
radius `δ`, and payload `v` via a `d`-step hybrid over `DCFPrivacy`. -/
theorem succinctBallDIF_key_indistinguishable {G : List Bool → List Bool} {m w d : ℕ}
    (hG : PseudorandomGenerator G (fun lam ↦ 2 * lam + 2 * m + 2))
    (hd : 0 < d) (x : Fin d → Fin w → Bool) (δ : ℕ) (v : ZMod (2 ^ m)) :
    ComputationallyIndistinguishable
      (fun lam ↦ (ProbComp.eval (succinctBallDIFGenZMod G lam m w hd x δ v)).map
        fun p ↦ encodeBallDIFKeys m w d p.2.coordKeys)
      (fun lam ↦ ProbComp.eval (succinctBallDIFSim G m w d lam)) := by
  let pSU : PMF ((Fin d → ZMod (2 ^ m)) × (Fin d → ZMod (2 ^ m))) :=
    PMF.uniformOfFintype _
  have hreal : ∀ lam,
      (pSU.bind fun su ↦
        (ProbComp.eval (difGenTuple G (bitsToZModPow2 m) (bitsToZModPow2 m) lam m w d
          (fun r ↦ clampedLo w δ (x r)) (fun r ↦ clampedHi w δ (x r))
          (fun r ↦ additiveShares hd v su.1 r - su.2 r))).map
          fun p ↦ encodeBallDIFKeys m w d p.2) =
      (ProbComp.eval (succinctBallDIFGenZMod G lam m w hd x δ v)).map
        fun p ↦ encodeBallDIFKeys m w d p.2.coordKeys := fun lam ↦ by
    simp only [pSU, ← PMF.uniformOfFintype_prod, succinctBallDIFGenZMod, succinctBallDIFGen,
      ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind,
      PMF.pure_bind, PMF.map, Function.comp_def]
  have hideal : ∀ lam,
      (pSU.bind fun _ ↦ ProbComp.eval (succinctBallDIFSim G m w d lam)) =
      ProbComp.eval (succinctBallDIFSim G m w d lam) := fun lam ↦ PMF.bind_const pSU _
  exact ci_congr hreal hideal
    (ci_bind_left pSU fun su ↦ difGenTuple_indistinguishable_sim hG d _ _ _)

/-- Any two `d`-dimensional `L_∞` balls `(x₀, δ₀, v₀)` and `(x₁, δ₁, v₁)` yield computationally
indistinguishable Party-1 keys. -/
theorem succinctBallDIF_keys_indistinguishable {G : List Bool → List Bool} {m w d : ℕ}
    (hG : PseudorandomGenerator G (fun lam ↦ 2 * lam + 2 * m + 2))
    (hd : 0 < d) (x₀ x₁ : Fin d → Fin w → Bool) (δ₀ δ₁ : ℕ) (v₀ v₁ : ZMod (2 ^ m)) :
    ComputationallyIndistinguishable
      (fun lam ↦ (ProbComp.eval (succinctBallDIFGenZMod G lam m w hd x₀ δ₀ v₀)).map
        fun p ↦ encodeBallDIFKeys m w d p.2.coordKeys)
      (fun lam ↦ (ProbComp.eval (succinctBallDIFGenZMod G lam m w hd x₁ δ₁ v₁)).map
        fun p ↦ encodeBallDIFKeys m w d p.2.coordKeys) :=
  (succinctBallDIF_key_indistinguishable hG hd x₀ δ₀ v₀).trans
    (succinctBallDIF_key_indistinguishable hG hd x₁ δ₁ v₁).symm

end SuccinctBallDIFPrivacy

/-! ### 4. Concrete non-vacuity witness #2 (`d = 2, w = 4, δ = 1`) -/

section WitnessBallDIF

private local instance fact_prime_seventeen_ball : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-- **Concrete witness #2 (`witness_succinctBallDIF_d2_w4_delta1`)**: at `d = 2, w = 4, δ = 1`
centered at `(2, 2)`:
1. Over `ZMod 17`, exact payload recovery at `(3, 2) ∈ ballLinfBits 1 (2, 2)`,
2. Over `ZMod 17`, exact uniformity at `(3, 5)` (1 coordinate misses) AND `(5, 5)` (both
   coordinates miss),
3. Over `ZMod (2 ^ 4)`, exact key size `2 * (2 * ((4 + 1) * 4 + (4 + 1) * 4 + 2 * 4 + 1)) = 196`
   bits, independent of `δ`. -/
theorem witness_succinctBallDIF_d2_w4_delta1 :
    letI : Fact (Nat.Prime 17) := ⟨by decide⟩
    let conv17 : List Bool → ZMod 17 := fun l ↦ (bitsToNatLE 4 l : ZMod 17)
    let x : Fin 2 → Fin 4 → Bool := ![natToBits 4 2, natToBits 4 2]
    let yIn : Fin 2 → Fin 4 → Bool := ![natToBits 4 3, natToBits 4 2]
    let yOneOut : Fin 2 → Fin 4 → Bool := ![natToBits 4 3, natToBits 4 5]
    let yAllOut : Fin 2 → Fin 4 → Bool := ![natToBits 4 5, natToBits 4 5]
    let v : ZMod 17 := 9
    (∃ K : SuccinctBallDIFKey 2 4 (ZMod 17) × SuccinctBallDIFKey 2 4 (ZMod 17),
      K ∈ (ProbComp.eval (succinctBallDIFGen (toyDCFExp 4) conv17 conv17 4 4 4
        (by omega) x 1 v)).support ∧
      succinctBallDIFEval (toyDCFExp 4) conv17 conv17 4 4 K.1 yIn +
        succinctBallDIFEval (toyDCFExp 4) conv17 conv17 4 4 K.2 yIn = v) ∧
    (ProbComp.eval (succinctBallDIFGen (toyDCFExp 4) conv17 conv17 4 4 4
        (by omega) x 1 v)).map (fun p ↦
          succinctBallDIFEval (toyDCFExp 4) conv17 conv17 4 4 p.1 yOneOut +
            succinctBallDIFEval (toyDCFExp 4) conv17 conv17 4 4 p.2 yOneOut) =
      PMF.uniformOfFintype (ZMod 17) ∧
    (ProbComp.eval (succinctBallDIFGen (toyDCFExp 4) conv17 conv17 4 4 4
        (by omega) x 1 v)).map (fun p ↦
          succinctBallDIFEval (toyDCFExp 4) conv17 conv17 4 4 p.1 yAllOut +
            succinctBallDIFEval (toyDCFExp 4) conv17 conv17 4 4 p.2 yAllOut) =
      PMF.uniformOfFintype (ZMod 17) ∧
    (∃ K : SuccinctBallDIFKey 2 4 (ZMod (2 ^ 4)) × SuccinctBallDIFKey 2 4 (ZMod (2 ^ 4)),
      K ∈ (ProbComp.eval (succinctBallDIFGenZMod (toyDCFExp 4) 4 4 4
        (by omega) x 1 5)).support ∧
      (encodeBallDIFKeys 4 4 2 K.2.coordKeys).length = 196) := by
  intro conv17 x yIn yOneOut yAllOut v
  have hIn : ballLinfBits 1 x yIn := fun r ↦ by
    fin_cases r <;> simp [x, yIn, bitsToNat_natToBits]
  have hOneOut : ¬ ballLinfBits 1 x yOneOut := fun h ↦ by
    have h1 := h 1
    simp [x, yOneOut, bitsToNat_natToBits] at h1
  have hAllOut : ¬ ballLinfBits 1 x yAllOut := fun h ↦ by
    have h0 := h 0
    simp [x, yAllOut, bitsToNat_natToBits] at h0
  obtain ⟨K17, hK17⟩ := (ProbComp.eval (succinctBallDIFGen (toyDCFExp 4) conv17 conv17 4 4 4
    (by omega) x 1 v)).support_nonempty
  obtain ⟨K16, hK16⟩ := (ProbComp.eval (succinctBallDIFGenZMod (toyDCFExp 4) 4 4 4
    (by omega) x 1 5)).support_nonempty
  refine ⟨⟨K17, hK17, succinctBallDIF_eval_add_eq _ _ _ 4 4 4 (by omega) x 1 v hK17 hIn⟩,
    succinctBallDIF_outOfBall_uniform _ _ _ 4 4 4 (by omega) x 1 v hOneOut,
    succinctBallDIF_outOfBall_uniform _ _ _ 4 4 4 (by omega) x 1 v hAllOut,
    ⟨K16, hK16, by simpa using succinctBallDIF_keySize_eq hK16⟩⟩

end WitnessBallDIF

end PaperLib.InformationTheory.Cryptography.PrivateSetIntersection.StructureAware
