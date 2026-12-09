module

public import PaperLib.InformationTheory.Cryptography.FunctionSecretSharing.DPF
public import CslibFrontier.Crypto.Computational.LPN
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
public import CslibFrontier.Crypto.Primitives.CorrelationRobust
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.PolyTime
import Cslib.Probability.PMF
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform

/-!
# Pseudorandom correlation generators for VOLE and silent random OT

A *pseudorandom correlation generator* (PCG) for subfield VOLE stretches two short correlated
seeds into a long VOLE correlation `w = u · Δ + v` with `u ∈ (ZMod 2)^M`, `Δ ∈ (ZMod 2)^κ`, by local
computation only. This module formalizes the construction of
Boyle–Couteau–Gilboa–Ishai–Kohl–Scholl (CRYPTO 2019, building on BCGI, CCS 2018) from a
multi-point DPF and a dual-LPN compression matrix,
together with the silent random OT derived from it (BCGIKRS, CCS 2019).

* The sender's seed holds `t` positions `α` on the `N = 2^d` domain points, giving the sparse error
  vector `e = ∑ⱼ 𝟙_{α j}`, and one key of a `t`-point DPF for `e · Δ`; the receiver's seed holds `Δ`
  and the other key. The DPF is `t · κ` independent BGI16 bit DPFs (`DPF.lean`).
* Expanding, the sender computes `u = H e` and `v = H · Eval(k₀)`, the receiver
  `w = H · Eval(k₁)`, for a public compression matrix `H : (ZMod 2)^N → (ZMod 2)^M`. DPF correctness
  gives `v + w = H (e · Δ) = u · Δ`.
* The sender's key hides `Δ` by DPF privacy. The receiver's key hides `α`, and then `u = H e` is
  pseudorandom by dual LPN for `H`.
* Silent ROT: the VOLE receiver, holding `(Δ, w)`, outputs `(H_cr(w), H_cr(w + Δ))`; the VOLE
  sender, holding `(u, v)`, learns `H_cr(v)`, the pad selected by its choice bit `u`.

## Main definitions

* `spDPFGen`, `spDPFEval`, `encSpDPFKey`: the sparse multi-point DPF with payloads in `(ZMod 2)^κ`.
* `sparseVec`, `sparseLaw`, `dualLPNReal`, `DualLPN`, `primalLPNReal`: the dual LPN assumption
  for a fixed code and its primal counterpart.
* `SubfieldVOLE`, `pcgVOLEGen`, `pcgVOLEExpand`: the PCG for subfield VOLE.
* `silentROTSender`, `silentROTReceiver`: silent random OT from subfield VOLE.

## Main results

* `spDPFEval_add_eq_sparseSum`, `spDPFKey_bitLength_eq`: multi-point correctness and the exact key
  length `t · κ · ((d + 1) λ + 2 d + 2)`.
* `spDPF_singleKey_indistinguishable`: single-key privacy, by a `t · κ`-hop hybrid (`ci_piLaw`)
  over `dpf_singleKey_indistinguishable`.
* `dualLPN_of_primalLPN`, `dualLPN_of_primalLPN_indistinguishable`: if `H A = 0` and `H` is onto,
  the syndrome of a primal LPN sample is a dual LPN sample and the syndrome of uniform is uniform.
* `pcgVOLE_valid`: every expanded seed pair is a valid subfield VOLE correlation, hence a valid
  `VOLECorrelation (ZMod 2) M` in each coordinate.
* `pcgVOLE_sender_hides_delta`, `pcgVOLE_receiver_secure`: the two PCG security properties.
* `silentROT_correct`, `silentROT_sender_privacy_le`: correctness, and sender privacy bounded by the
  correlation-robustness advantage of the hash family.
* Non-vacuity at `d = 2, t = 2, M = 2, κ = 2` with an explicit `toyH`, including `toyH_dualLPN`.

## Implementation notes

The columns of `H` are indexed by the domain points `Fin d → Bool` themselves (`N = 2^d`). As in
`DPF.lean` the depth `d`, and here also `t`, `κ` and `M`, are fixed while the PRG seed length `λ`
grows, so `DualLPN` is a hypothesis about constant ensembles. A hybrid hop must sample the
surrounding components; the ideal DPF key words are sampled by the last BGI16 hop reduction on a
uniform challenge (`samplable_uniformDPFKeyWord`), so samplability is only asked from parameter `1`
on (`Samplable`). We use the cslib naming of VOLE: the VOLE sender holds `(u, v)` and is the OT
receiver; the VOLE receiver holds `(Δ, w)` and is the OT sender.

## References

* E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Scholl, *Efficient Pseudorandom
  Correlation Generators: Silent OT Extension and More*, CRYPTO 2019,
  doi:10.1007/978-3-030-26954-8_16.
* E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, L. Kohl, P. Rindal, P. Scholl, *Efficient Two-Round
  OT Extension and Silent Non-Interactive Secure Computation*, CCS 2019,
  doi:10.1145/3319535.3354255.
* E. Boyle, G. Couteau, N. Gilboa, Y. Ishai, *Compressing Vector OLE*, CCS 2018,
  doi:10.1145/3243734.3243868.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.FunctionSecretSharing

open Cslib Cslib.Crypto Cslib.Probability Cslib.BitString Turing.MultiTapeTM
open scoped Matrix

/-! ### Independent products of two-party generators -/

section Product

variable {X : Type}

/-- Run `n` independent two-party generators and collect each party's outputs. -/
noncomputable def piGen : (n : ℕ) → (Fin n → ProbComp (X × X)) →
    ProbComp ((Fin n → X) × (Fin n → X))
  | 0, _ => pure (Fin.elim0, Fin.elim0)
  | n + 1, g => do
    let p ← g 0
    let r ← piGen n (fun i => g i.succ)
    pure (Fin.cons p.1 r.1, Fin.cons p.2 r.2)

/-- Concatenate the encodings of `n` components. -/
def piEnc (enc : X → List Bool) : (n : ℕ) → (Fin n → X) → List Bool
  | 0, _ => []
  | n + 1, k => enc (k 0) ++ piEnc enc n (fun i => k i.succ)

/-- The law of the concatenation of two independent words. -/
noncomputable def appendLaw (P Q : PMF (List Bool)) : PMF (List Bool) :=
  P.bind fun x => Q.map (x ++ ·)

/-- The law of the concatenation of `n` independent words. -/
noncomputable def piLaw : (n : ℕ) → (Fin n → PMF (List Bool)) → PMF (List Bool)
  | 0, _ => PMF.pure []
  | n + 1, D => appendLaw (D 0) (piLaw n fun i => D i.succ)

theorem mem_support_piGen : ∀ (n : ℕ) (g : Fin n → ProbComp (X × X)) {k₀ k₁ : Fin n → X},
    (k₀, k₁) ∈ (ProbComp.eval (piGen n g)).support →
      ∀ i, (k₀ i, k₁ i) ∈ (ProbComp.eval (g i)).support
  | 0, _, _, _, _, i => i.elim0
  | n + 1, g, k₀, k₁, h, i => by
    simp only [piGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind, PMF.support_pure,
      Set.mem_iUnion, Set.mem_singleton_iff, Prod.mk.injEq, exists_prop] at h
    obtain ⟨p, hp, r, hr, rfl, rfl⟩ := h
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hp
    · simpa using mem_support_piGen n _ hr i

theorem length_piEnc {enc : X → List Bool} {L : ℕ} : ∀ (n : ℕ) (k : Fin n → X),
    (∀ i, (enc (k i)).length = L) → (piEnc enc n k).length = n * L
  | 0, _, _ => by simp [piEnc]
  | n + 1, k, h => by
    rw [piEnc, List.length_append, h 0, length_piEnc n _ fun i => h i.succ]
    ring

theorem map_eval_piGen (enc : X → List Bool) (b : Bool) : ∀ (n : ℕ)
    (g : Fin n → ProbComp (X × X)),
    (ProbComp.eval (piGen n g)).map (fun p => piEnc enc n (if b then p.2 else p.1)) =
      piLaw n fun i => (ProbComp.eval (g i)).map fun p => enc (if b then p.2 else p.1)
  | 0, g => by simp [piGen, piEnc, piLaw]
  | n + 1, g => by
    rw [piLaw, ← map_eval_piGen enc b n, appendLaw]
    simp only [piGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind, PMF.pure_map,
      PMF.bind_map, PMF.map_comp, Function.comp_def]
    cases b <;> simp [piEnc, PMF.map, Function.comp_def]

end Product

/-! ### Sparse multi-point DPF -/

/-- A Boolean as an element of `ZMod 2`. -/
def zmodOfBool (b : Bool) : ZMod 2 := if b then 1 else 0

theorem zmodOfBool_add (a b : Bool) : zmodOfBool a + zmodOfBool b = zmodOfBool (a ^^ b) := by
  cases a <;> cases b <;> decide

theorem zmodOfBool_decide (z : ZMod 2) : zmodOfBool (decide (z = 1)) = z := by
  revert z; decide

/-- Keys of the `t`-point DPF with payloads in `(ZMod 2)^κ`: one bit DPF key per point and
payload coordinate. -/
abbrev SpDPFKey (d κ t : ℕ) := Fin t → Fin κ → DPFKey d

/-- **Sparse multi-point DPF key generation**: `t · κ` independent BGI16 bit DPFs, one for
every point `α j` and every coordinate `i` of its payload `β j`. -/
noncomputable def spDPFGen (G : List Bool → List Bool) (lam d κ t : ℕ)
    (α : Fin t → Fin d → Bool) (β : Fin t → Fin κ → ZMod 2) :
    ProbComp (SpDPFKey d κ t × SpDPFKey d κ t) :=
  piGen t fun j => piGen κ fun i => dpfGen G lam d (α j) (decide (β j i = 1))

/-- **Sparse multi-point DPF evaluation**: the sum over the `t` points of the bit evaluations,
coordinatewise in `(ZMod 2)^κ`. -/
def spDPFEval (G : List Bool → List Bool) (lam : ℕ) {d κ t : ℕ} (k : SpDPFKey d κ t)
    (x : Fin d → Bool) : Fin κ → ZMod 2 :=
  fun i => ∑ j, zmodOfBool (dpfEval G lam (k j i) x)

/-- The wire encoding of a sparse DPF key: the concatenation of its `t · κ` DPF keys. -/
def encSpDPFKey {d κ t : ℕ} (k : SpDPFKey d κ t) : List Bool :=
  piEnc (piEnc (fun k' => encDPFKey d k') κ) t k

theorem mem_support_dpfGen_of_spDPFGen {G : List Bool → List Bool} {lam d κ t : ℕ}
    {α : Fin t → Fin d → Bool} {β : Fin t → Fin κ → ZMod 2} {k₀ k₁ : SpDPFKey d κ t}
    (hk : (k₀, k₁) ∈ (ProbComp.eval (spDPFGen G lam d κ t α β)).support) (j : Fin t)
    (i : Fin κ) :
    (k₀ j i, k₁ j i) ∈ (ProbComp.eval (dpfGen G lam d (α j) (decide (β j i = 1)))).support :=
  mem_support_piGen κ _ (mem_support_piGen t _ hk j) i

/-- **Multi-point correctness.** The two evaluations add up to the sparse sum
`∑ⱼ f_{α j, β j}` of point functions. -/
theorem spDPFEval_add_eq_sparseSum {G : List Bool → List Bool} {lam d κ t : ℕ}
    {α : Fin t → Fin d → Bool} {β : Fin t → Fin κ → ZMod 2} {k₀ k₁ : SpDPFKey d κ t}
    (hk : (k₀, k₁) ∈ (ProbComp.eval (spDPFGen G lam d κ t α β)).support) (x : Fin d → Bool) :
    spDPFEval G lam k₀ x + spDPFEval G lam k₁ x = ∑ j, pointFn (α j) (β j) x := by
  funext i
  simp only [Pi.add_apply, spDPFEval, Finset.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zmodOfBool_add, dpfEval_xor_eq_pointFn G lam d (α j) _
    (mem_support_dpfGen_of_spDPFGen hk j i) x]
  rw [pointFn_apply, pointFn_apply]
  by_cases hx : x = α j
  · simp [hx, zmodOfBool_decide]
  · simp [hx, zmodOfBool]

/-- **Key length.** Each party's sparse DPF key has exactly
`t · κ · ((d + 1) λ + 2 d + 2)` bits: `O(t κ λ log N)` for the domain size `N = 2^d`. -/
theorem spDPFKey_bitLength_eq {G : List Bool → List Bool} {lam d κ t : ℕ}
    {α : Fin t → Fin d → Bool} {β : Fin t → Fin κ → ZMod 2} {k₀ k₁ : SpDPFKey d κ t}
    (hk : (k₀, k₁) ∈ (ProbComp.eval (spDPFGen G lam d κ t α β)).support) (b : Bool) :
    (encSpDPFKey (if b then k₁ else k₀)).length = t * (κ * ((d + 1) * lam + 2 * d + 2)) := by
  refine length_piEnc t _ fun j => length_piEnc κ _ fun i => ?_
  have h := dpfKey_bitLength_eq (mem_support_dpfGen_of_spDPFGen hk j i) b
  cases b <;> simpa using h

/-! ### Hybrids over independent components -/

/-- An ensemble of words is *efficiently samplable* when one uniform strict PPT program, given the
unary parameter, samples it at all but finitely many parameters. -/
def Samplable (X : ℕ → PMF (List Bool)) : Prop :=
  ∃ S : ℕ → ProbComp (List Bool), IsPPTOn encUnary encBits S ∧
    ∀ᶠ n in Filter.atTop, ProbComp.eval (S n) = X n

/-- Indistinguishability only depends on the ensembles at all but finitely many parameters. -/
theorem ci_congr_eventually {X X' Y Y' : ℕ → PMF (List Bool)}
    (h : ComputationallyIndistinguishable X Y) (hX : ∀ᶠ n in Filter.atTop, X n = X' n)
    (hY : ∀ᶠ n in Filter.atTop, Y n = Y' n) : ComputationallyIndistinguishable X' Y' := by
  intro adversary hadversary
  refine (h adversary hadversary).congr' ?_
  filter_upwards [hX, hY] with n hx hy
  simp only [hx, hy]

theorem Samplable.congr_eventually {X Y : ℕ → PMF (List Bool)} (hX : Samplable X)
    (h : ∀ᶠ n in Filter.atTop, X n = Y n) : Samplable Y := by
  obtain ⟨S, hS, hSX⟩ := hX
  exact ⟨S, hS, by filter_upwards [hSX, h] with n h₁ h₂ using h₁.trans h₂⟩

theorem Samplable.appendLaw {X Y : ℕ → PMF (List Bool)} (hX : Samplable X) (hY : Samplable Y) :
    Samplable fun n => appendLaw (X n) (Y n) := by
  obtain ⟨SX, hSX, hX⟩ := hX
  obtain ⟨SY, hSY, hY⟩ := hY
  refine ⟨fun n => SX n >>= fun x => (x ++ ·) <$> SY n, ?_, ?_⟩
  · refine hSX.bind_with (IsPPTOn.prefix (hSY.preprocess ?_) ?_) <;> fun_prop
  · filter_upwards [hX, hY] with n hx hy
    simp [FunctionSecretSharing.appendLaw, hx, hy]

theorem samplable_const (w : List Bool) : Samplable fun _ => PMF.pure w :=
  ⟨fun _ => pure w, ComputableInPolyTime.isPPTOn (by fun_prop), Filter.Eventually.of_forall
    fun _ => rfl⟩

theorem samplable_piLaw : ∀ (n : ℕ) (D : Fin n → ℕ → PMF (List Bool)),
    (∀ i, Samplable (D i)) → Samplable fun lam => piLaw n fun i => D i lam
  | 0, _, _ => by simpa [piLaw] using samplable_const []
  | n + 1, D, h => by
    simpa [piLaw] using (h 0).appendLaw (samplable_piLaw n (fun i => D i.succ) fun i => h i.succ)

theorem appendLaw_comm_bind (P Q : PMF (List Bool)) :
    appendLaw P Q = Q.bind fun w => P.map (· ++ w) := by
  simp only [FunctionSecretSharing.appendLaw, PMF.map]
  exact PMF.bind_comm _ _ _

/-- **Hybrid over a concatenation.** If `X ≈ X'` and `Y ≈ Y'`, then the concatenations of
independent samples are indistinguishable, provided `X` and `Y'` are efficiently samplable (they
are simulated by the two reductions). -/
theorem ci_appendLaw {X X' Y Y' : ℕ → PMF (List Bool)} (hX : Samplable X) (hY' : Samplable Y')
    (h₁ : ComputationallyIndistinguishable X X') (h₂ : ComputationallyIndistinguishable Y Y') :
    ComputationallyIndistinguishable (fun n => appendLaw (X n) (Y n))
      (fun n => appendLaw (X' n) (Y' n)) := by
  obtain ⟨SX, hSX, hXe⟩ := hX
  obtain ⟨SY, hSY, hYe⟩ := hY'
  have hp₁ : IsPPT encBits (fun n w => (· ++ w) <$> SX n) := by
    refine IsPPTOn.isPPT (IsPPTOn.map_with (hSX.preprocess ?_) ?_) <;> fun_prop
  have hp₂ : IsPPT encBits (fun n w => (w ++ ·) <$> SY n) := by
    refine IsPPTOn.isPPT (IsPPTOn.prefix (hSY.preprocess ?_) ?_) <;> fun_prop
  have step₁ : ComputationallyIndistinguishable (fun n => appendLaw (X n) (Y n))
      (fun n => appendLaw (X n) (Y' n)) := by
    refine ci_congr_eventually (h₂.bind hp₁) ?_ ?_ <;>
    · filter_upwards [hXe] with n hx
      simp only [ProbComp.eval_map, hx, appendLaw_comm_bind]
  have step₂ : ComputationallyIndistinguishable (fun n => appendLaw (X n) (Y' n))
      (fun n => appendLaw (X' n) (Y' n)) := by
    refine ci_congr_eventually (h₁.bind hp₂) ?_ ?_ <;>
    · filter_upwards [hYe] with n hy
      simp only [ProbComp.eval_map, hy, FunctionSecretSharing.appendLaw]
  exact step₁.trans step₂

/-- **Hybrid over `n` independent components**, one hop per component. -/
theorem ci_piLaw : ∀ (n : ℕ) (D D' : Fin n → ℕ → PMF (List Bool)),
    (∀ i, Samplable (D i)) → (∀ i, Samplable (D' i)) →
    (∀ i, ComputationallyIndistinguishable (D i) (D' i)) →
    ComputationallyIndistinguishable (fun lam => piLaw n fun i => D i lam)
      (fun lam => piLaw n fun i => D' i lam)
  | 0, _, _, _, _, _ => by simpa [piLaw] using ComputationallyIndistinguishable.refl _
  | n + 1, D, D', hD, hD', h => by
    simpa [piLaw] using ci_appendLaw (hD 0)
      (samplable_piLaw n (fun i => D' i.succ) fun i => hD' i.succ) (h 0)
      (ci_piLaw n _ _ (fun i => hD i.succ) (fun i => hD' i.succ) fun i => h i.succ)

/-- **Averaging over a finite index.** Mixing computationally indistinguishable families with a
common law over a finite type preserves indistinguishability: the advantage of a mixture is at most
the sum of the finitely many component advantages. -/
theorem ci_bind_of_finite {A : Type} [Finite A] (μ : PMF A) {X Y : A → ℕ → PMF (List Bool)}
    (h : ∀ a, ComputationallyIndistinguishable (X a) (Y a)) :
    ComputationallyIndistinguishable (fun n => μ.bind fun a => X a n)
      (fun n => μ.bind fun a => Y a n) := by
  have := Fintype.ofFinite A
  intro adversary hadversary
  refine negligible_of_le (Negligible.sum Finset.univ fun a _ => h a adversary hadversary)
    fun n => ?_
  have hmix : ∀ Z : A → ℕ → PMF (List Bool), distinguishingGame (μ.bind fun a => Z a n)
      (adversary n) = μ.bind fun a => distinguishingGame (Z a n) (adversary n) := by
    intro Z
    simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_bind]
  dsimp only
  rw [hmix, hmix, Finset.sum_apply, ← ENNReal.coe_le_coe]
  refine (Game.coe_advantage_bind_le_tsum μ _ _).trans ?_
  rw [tsum_fintype, ENNReal.ofNNReal_finsetSum]
  exact Finset.sum_le_sum fun a _ => (mul_le_mul_of_nonneg_right (PMF.coe_le_one μ a)
    zero_le).trans_eq (one_mul _)

/-! ### Single-key privacy of the sparse DPF -/

/-- A sampler for the key word of party `b` of a BGI16 DPF: two uniform seeds and the tail. -/
noncomputable def dpfKeySampler (G : List Bool → List Bool) (d : ℕ) (α : Fin d → Bool)
    (β b : Bool) (lam : ℕ) : ProbComp (List Bool) := do
  let s ← BitString.sampleList lam
  let s' ← BitString.sampleList lam
  pure (s ++ b :: tailWord G lam β d α (s, b) (s', !b))

theorem samplable_dpfKeyLaw {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) (d : ℕ) (α : Fin d → Bool) (β b : Bool) :
    Samplable fun lam => (ProbComp.eval (dpfGen G lam d α β)).map
      (fun p => encDPFKey d (if b then p.2 else p.1)) := by
  refine ⟨dpfKeySampler G d α β b, ?_, Filter.Eventually.of_forall fun lam => ?_⟩
  · have hT : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool =>
        tailWord G q.1.1 β d α (q.1.2, b) (q.2, !b))
        (encPair (encPair encUnary encBits) encBits) encBits :=
      polyTime_tailWord hG β d α (by fun_prop) (by fun_prop) (by fun_prop)
    have hW : ComputableInPolyTime (fun q : (ℕ × List Bool) × List Bool =>
        q.1.2 ++ b :: tailWord G q.1.1 β d α (q.1.2, b) (q.2, !b))
        (encPair (encPair encUnary encBits) encBits) encBits :=
      ComputableInPolyTime.bitsAppend (by fun_prop)
        (ComputableInPolyTime.bitsCons (ComputableInPolyTime.const b) hT)
    exact (ComputableInPolyTime.sampleList (by fun_prop)).bind_with
      ((ComputableInPolyTime.sampleList (by fun_prop)).bind_with hW.isPPTOn)
  · dsimp only
    rw [map_eval_dpfGen]
    simp [dpfKeySampler, PMF.map, Function.comp_def]

/-- The ideal key words are efficiently samplable (from parameter `1` on): for depth `d + 1` the
last hop reduction of the BGI16 hybrid, fed a uniform challenge, samples them. -/
theorem samplable_uniformDPFKeyWord {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) (d : ℕ) (α : Fin d → Bool) (β b : Bool) :
    Samplable fun lam => ProbComp.eval (uniformDPFKeyWord d lam b) := by
  cases d with
  | zero =>
    refine (samplable_dpfKeyLaw hG 0 α β b).congr_eventually ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [← hybrid_zero G β 0 α b n, hybrid_last G β 0 α b hn]
  | succ j =>
    refine ⟨fun n => BitString.sampleList (2 * n + 2) >>= fun w =>
      hopReduction G β (j + 1) α b j n w, ?_, ?_⟩
    · exact (ComputableInPolyTime.sampleList (by fun_prop)).bind_with
        (isPPT_hopReduction hG β (j + 1) α b j).on
    · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [ProbComp.eval_bind, BitString.eval_sampleList,
        bind_uniform_hopReduction G β α b (Nat.lt_succ_self j) n, hybrid_last G β _ α b hn]

/-- The ideal key word of party `b` of the sparse DPF: `t · κ` independent ideal DPF key words. -/
noncomputable def spDPFIdealLaw (d κ t lam : ℕ) (b : Bool) : PMF (List Bool) :=
  piLaw t fun _ => piLaw κ fun _ => ProbComp.eval (uniformDPFKeyWord d lam b)

theorem map_eval_spDPFGen (G : List Bool → List Bool) (lam d κ t : ℕ)
    (α : Fin t → Fin d → Bool) (β : Fin t → Fin κ → ZMod 2) (b : Bool) :
    (ProbComp.eval (spDPFGen G lam d κ t α β)).map
        (fun p => encSpDPFKey (if b then p.2 else p.1)) =
      piLaw t fun j => piLaw κ fun i => (ProbComp.eval (dpfGen G lam d (α j)
        (decide (β j i = 1)))).map (fun p => encDPFKey d (if b then p.2 else p.1)) := by
  rw [spDPFGen]
  simp only [encSpDPFKey]
  rw [map_eval_piGen]
  congr 1
  funext j
  rw [map_eval_piGen]

theorem samplable_spDPFKeyLaw {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) (d κ t : ℕ) (α : Fin t → Fin d → Bool)
    (β : Fin t → Fin κ → ZMod 2) (b : Bool) :
    Samplable fun lam => (ProbComp.eval (spDPFGen G lam d κ t α β)).map
      (fun p => encSpDPFKey (if b then p.2 else p.1)) := by
  simp only [map_eval_spDPFGen]
  exact samplable_piLaw t _ fun j => samplable_piLaw κ _ fun i => samplable_dpfKeyLaw hG d _ _ b

theorem samplable_spDPFIdealLaw {G : List Bool → List Bool}
    (hG : ComputableInPolyTime G encBits encBits) (d κ t : ℕ) (b : Bool) :
    Samplable fun lam => spDPFIdealLaw d κ t lam b :=
  samplable_piLaw t _ fun _ => samplable_piLaw κ _ fun _ =>
    samplable_uniformDPFKeyWord hG d (fun _ => false) false b

/-- **Single-key privacy of the sparse DPF.** Under a length-doubling PRG, each party's sparse DPF
key is computationally indistinguishable from `t · κ` independent ideal DPF key words, whatever
the points and payloads: a `t · κ`-hop hybrid over `dpf_singleKey_indistinguishable`. -/
theorem spDPF_singleKey_indistinguishable {G : List Bool → List Bool}
    (hG : PseudorandomGenerator G (fun lam => 2 * lam + 2)) (d κ t : ℕ) (b : Bool)
    (α : Fin t → Fin d → Bool) (β : Fin t → Fin κ → ZMod 2) :
    ComputationallyIndistinguishable
      (fun lam => (ProbComp.eval (spDPFGen G lam d κ t α β)).map
        (fun p => encSpDPFKey (if b then p.2 else p.1)))
      (fun lam => spDPFIdealLaw d κ t lam b) := by
  simp only [map_eval_spDPFGen, spDPFIdealLaw]
  exact ci_piLaw t _ _
    (fun j => samplable_piLaw κ _ fun i => samplable_dpfKeyLaw hG.polyTime d _ _ b)
    (fun _ => samplable_piLaw κ _ fun _ =>
      samplable_uniformDPFKeyWord hG.polyTime d (fun _ => false) false b)
    fun j => ci_piLaw κ _ _ (fun i => samplable_dpfKeyLaw hG.polyTime d _ _ b)
      (fun _ => samplable_uniformDPFKeyWord hG.polyTime d (fun _ => false) false b)
      fun i => dpf_singleKey_indistinguishable hG d b (α j) _

/-! ### Dual LPN and the primal-to-dual bridge -/

/-- The encoding of a vector over `ZMod 2` as a bit word. -/
def encGF2 {M : ℕ} (u : Fin M → ZMod 2) : List Bool := List.ofFn fun m => decide (u m = 1)

/-- `ZMod 2` and `Bool` are in bijection. -/
def zmodBoolEquiv : ZMod 2 ≃ Bool where
  toFun z := decide (z = 1)
  invFun := zmodOfBool
  left_inv := zmodOfBool_decide
  right_inv b := by cases b <;> decide

/-- The `t`-sparse error vector `e = ∑ⱼ 𝟙_{α j}` on the `N = 2^d` points (collisions cancel). -/
def sparseVec {d t : ℕ} (α : Fin t → Fin d → Bool) : (Fin d → Bool) → ZMod 2 :=
  fun x => ∑ j, pointFn (α j) (1 : ZMod 2) x

/-- The law of the sparse error vector for independent uniform positions. -/
noncomputable def sparseLaw (d t : ℕ) : PMF ((Fin d → Bool) → ZMod 2) :=
  (PMF.uniformOfFintype (Fin t → Fin d → Bool)).map sparseVec

/-- The dual-LPN (syndrome) sample `H e` for a public compression matrix `H` and an error
`e ← law`. -/
noncomputable def dualLPNReal {M : ℕ} {ι : Type} [Fintype ι] (H : Matrix (Fin M) ι (ZMod 2))
    (law : PMF (ι → ZMod 2)) : PMF (Fin M → ZMod 2) :=
  law.map (H *ᵥ ·)

/-- **Dual LPN** for the fixed public code `H` and error law: the syndrome `H e` is
computationally indistinguishable from a uniform vector. The code is fixed, like the depth of the
DPF, so the ensembles are constant in the security parameter. -/
def DualLPN {M : ℕ} {ι : Type} [Fintype ι] (H : Matrix (Fin M) ι (ZMod 2))
    (law : PMF (ι → ZMod 2)) : Prop :=
  ComputationallyIndistinguishable (fun _ => (dualLPNReal H law).map encGF2)
    (fun _ => (PMF.uniformOfFintype (Fin M → ZMod 2)).map encGF2)

/-- The primal LPN sample `A s + e` for a fixed code `A`, a secret `s ← secretLaw` and an error
`e ← noiseLaw`. With `A` uniform, a uniform secret and `noiseLaw = lpnNoise m τ` this is the
sample of `Cslib.Crypto.DecisionLPN`. -/
noncomputable def primalLPNReal {m n : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (secretLaw : PMF (Fin n → ZMod 2)) (noiseLaw : PMF (Fin m → ZMod 2)) :
    PMF (Fin m → ZMod 2) :=
  secretLaw.bind fun s => noiseLaw.map fun e => A *ᵥ s + e

/-- Independent Bernoulli noise `bernoulliZMod2 τ` on `m` coordinates, as in LPN. -/
noncomputable def lpnNoise (m : ℕ) (τ : unitInterval) : PMF (Fin m → ZMod 2) :=
  PMF.pi fun _ => bernoulliZMod2 τ

/-- A surjective additive map between finite groups pushes the uniform law to the uniform law:
the pushforward is invariant under all translations. -/
theorem uniformOfFintype_map_of_surjective {A B : Type} [AddCommGroup A] [Fintype A]
    [Nonempty A] [AddCommGroup B] [Fintype B] [Nonempty B] (f : A →+ B)
    (hf : Function.Surjective f) : (PMF.uniformOfFintype A).map f = PMF.uniformOfFintype B := by
  classical
  set μ := (PMF.uniformOfFintype A).map f with hμ
  have hshift : ∀ x' z, μ (z + f x') = μ z := by
    intro x' z
    simp only [hμ, PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype]
    exact (Fintype.sum_equiv (Equiv.addRight x') _ _ fun a => by simp [map_add]).symm
  have hconst : ∀ y, μ y = μ 0 := fun y => by
    obtain ⟨x', rfl⟩ := hf y
    simpa using hshift x' 0
  have hsum : ∑ y, μ y = 1 := by simpa only [tsum_fintype] using μ.tsum_coe
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  ext y
  rw [hconst, PMF.uniformOfFintype_apply]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm])

/-- Matrix-vector multiplication as an additive map. -/
def mulVecHom {M : ℕ} {ι : Type} [Fintype ι] (H : Matrix (Fin M) ι (ZMod 2)) :
    (ι → ZMod 2) →+ (Fin M → ZMod 2) where
  toFun v := H *ᵥ v
  map_zero' := Matrix.mulVec_zero H
  map_add' := Matrix.mulVec_add H

/-- **Primal-to-dual bridge.** If `H A = 0` and `v ↦ H v` is onto, then `H (A s + e) = H e`, so
the syndrome of a primal LPN sample is a dual LPN sample, and the syndrome of a uniform vector is
uniform. -/
theorem dualLPN_of_primalLPN {M m n : ℕ} (H : Matrix (Fin M) (Fin m) (ZMod 2))
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (hHA : H * A = 0)
    (hH : Function.Surjective (H *ᵥ ·)) (secretLaw : PMF (Fin n → ZMod 2))
    (noiseLaw : PMF (Fin m → ZMod 2)) :
    (primalLPNReal A secretLaw noiseLaw).map (H *ᵥ ·) = dualLPNReal H noiseLaw ∧
      (PMF.uniformOfFintype (Fin m → ZMod 2)).map (H *ᵥ ·) =
        PMF.uniformOfFintype (Fin M → ZMod 2) := by
  refine ⟨?_, uniformOfFintype_map_of_surjective (mulVecHom H) hH⟩
  simp only [primalLPNReal, dualLPNReal, PMF.map_bind, PMF.map_comp, Function.comp_def,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, hHA, Matrix.zero_mulVec, zero_add, PMF.bind_const]

/-- **Dual LPN from primal LPN.** If the fixed-code primal LPN sample is indistinguishable from
uniform and the syndrome map is efficiently computable on encodings, then dual LPN holds. -/
theorem dualLPN_of_primalLPN_indistinguishable {M m n : ℕ} (H : Matrix (Fin M) (Fin m) (ZMod 2))
    (A : Matrix (Fin m) (Fin n) (ZMod 2)) (hHA : H * A = 0)
    (hH : Function.Surjective (H *ᵥ ·)) (secretLaw : PMF (Fin n → ZMod 2))
    (noiseLaw : PMF (Fin m → ZMod 2))
    (hLPN : ComputationallyIndistinguishable
      (fun _ => (primalLPNReal A secretLaw noiseLaw).map encGF2)
      (fun _ => (PMF.uniformOfFintype (Fin m → ZMod 2)).map encGF2))
    {syndrome : ℕ → List Bool → ProbComp (List Bool)} (hsyn : IsPPT encBits syndrome)
    (hsyn_eval : ∀ k u, ProbComp.eval (syndrome k (encGF2 u)) = PMF.pure (encGF2 (H *ᵥ u))) :
    DualLPN H noiseLaw := by
  obtain ⟨h₁, h₂⟩ := dualLPN_of_primalLPN H A hHA hH secretLaw noiseLaw
  have h := hLPN.bind hsyn
  simp only [PMF.bind_map, Function.comp_def, hsyn_eval] at h
  rw [DualLPN, ← h₁, ← h₂]
  simpa only [PMF.map_comp, PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind] using h

/-- Regular syndrome decoding is exactly uniform when the columns of `H` enumerate
`(ZMod 2)^M`: then each `H 𝟙_{α j}` is uniform, and so is their sum. -/
theorem dualLPNReal_sparseLaw_eq_uniform {M d t : ℕ} (H : Matrix (Fin M) (Fin d → Bool) (ZMod 2))
    (hH : Function.Bijective fun x => H *ᵥ pointFn x (1 : ZMod 2)) :
    dualLPNReal H (sparseLaw d (t + 1)) = PMF.uniformOfFintype (Fin M → ZMod 2) := by
  set φ := Equiv.ofBijective _ hH
  let S : (Fin (t + 1) → Fin M → ZMod 2) →+ (Fin M → ZMod 2) :=
    { toFun := fun g => ∑ j, g j
      map_zero' := by simp
      map_add' := fun g g' => by simp [Finset.sum_add_distrib] }
  have hS : Function.Surjective S := fun y => ⟨Pi.single 0 y, by simp [S]⟩
  have hcomp : ((H *ᵥ ·) ∘ sparseVec : (Fin (t + 1) → Fin d → Bool) → Fin M → ZMod 2) =
      S ∘ (Equiv.piCongrRight fun _ : Fin (t + 1) => φ) := by
    funext α
    have hsv : sparseVec α = ∑ j, pointFn (α j) (1 : ZMod 2) := by
      funext x
      simp [sparseVec]
    rw [Function.comp_apply, hsv, Matrix.mulVec_sum]
    rfl
  rw [dualLPNReal, sparseLaw, PMF.map_comp, hcomp, ← PMF.map_comp,
    Cslib.Probability.PMF.uniformOfFintype_map_equiv]
  exact uniformOfFintype_map_of_surjective S hS

/-! ### PCG for subfield VOLE -/

/-- A subfield VOLE correlation of length `M` over `ZMod 2 ⊆ (ZMod 2)^κ`: the sender holds
`u ∈ (ZMod 2)^M` and `v ∈ ((ZMod 2)^κ)^M`, the receiver holds `Δ ∈ (ZMod 2)^κ` and
`w ∈ ((ZMod 2)^κ)^M`. -/
structure SubfieldVOLE (M κ : ℕ) where
  /-- The sender's vector of authenticated bits. -/
  u : Fin M → ZMod 2
  /-- The sender's vector of MAC masks. -/
  v : Fin M → Fin κ → ZMod 2
  /-- The receiver's global key `Δ`. -/
  delta : Fin κ → ZMod 2
  /-- The receiver's vector of MAC tags. -/
  w : Fin M → Fin κ → ZMod 2

namespace SubfieldVOLE

variable {M κ : ℕ}

/-- The subfield VOLE relation `w m = u m • Δ + v m`. -/
def Valid (c : SubfieldVOLE M κ) : Prop := ∀ m, c.w m = c.u m • c.delta + c.v m

/-- The `i`-th coordinate of a subfield VOLE correlation, a VOLE correlation over `ZMod 2`. -/
def toVOLE (c : SubfieldVOLE M κ) (i : Fin κ) :
    Cslib.Crypto.Protocols.VOLE.VOLECorrelation (ZMod 2) M where
  u := c.u
  v m := c.v m i
  delta := c.delta i
  w m := c.w m i

theorem Valid.toVOLE {c : SubfieldVOLE M κ} (h : c.Valid) (i : Fin κ) : (c.toVOLE i).Valid :=
  fun m => by simpa [SubfieldVOLE.toVOLE] using congrFun (h m) i

end SubfieldVOLE

theorem gf2_add_self {κ : ℕ} (a : Fin κ → ZMod 2) : a + a = 0 := by
  funext i
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize a i = z
  revert z
  decide

/-- Compress a `(ZMod 2)^κ`-valued vector on the domain points with the public matrix `H`. -/
def mulVecK {M κ : ℕ} {ι : Type} [Fintype ι] (H : Matrix (Fin M) ι (ZMod 2))
    (f : ι → Fin κ → ZMod 2) : Fin M → Fin κ → ZMod 2 :=
  fun m => ∑ x, H m x • f x

/-- The sender's seed: the sparse positions `α` and its sparse DPF key. -/
abbrev SenderSeed (d κ t : ℕ) := (Fin t → Fin d → Bool) × SpDPFKey d κ t

/-- The receiver's seed: the global key `Δ` and its sparse DPF key. -/
abbrev ReceiverSeed (d κ t : ℕ) := (Fin κ → ZMod 2) × SpDPFKey d κ t

/-- **PCG seed generation for subfield VOLE.** Sample the sparse positions `α`, the global key
`Δ`, and sparse DPF keys for the sparse vector `e · Δ = ∑ⱼ f_{α j, Δ}`. -/
noncomputable def pcgVOLEGen (G : List Bool → List Bool) (lam d κ t : ℕ) :
    ProbComp (SenderSeed d κ t × ReceiverSeed d κ t) := do
  let α ← ProbComp.uniform (Fin t → Fin d → Bool)
  let Δ ← ProbComp.uniform (Fin κ → ZMod 2)
  let k ← spDPFGen G lam d κ t α fun _ => Δ
  pure ((α, k.1), (Δ, k.2))

/-- **PCG expansion.** Each party expands its own seed locally: the sender computes `u = H e` and
`v = H · Eval(k₀)`, the receiver computes `w = H · Eval(k₁)`. -/
def pcgVOLEExpand (G : List Bool → List Bool) (lam : ℕ) {M d κ t : ℕ}
    (H : Matrix (Fin M) (Fin d → Bool) (ZMod 2)) (s₀ : SenderSeed d κ t)
    (s₁ : ReceiverSeed d κ t) : SubfieldVOLE M κ where
  u := H *ᵥ sparseVec s₀.1
  v := mulVecK H (spDPFEval G lam s₀.2)
  delta := s₁.1
  w := mulVecK H (spDPFEval G lam s₁.2)

theorem pointFn_eq_smul {d κ : ℕ} (a x : Fin d → Bool) (Δ : Fin κ → ZMod 2) :
    pointFn a Δ x = pointFn a (1 : ZMod 2) x • Δ := by
  rw [pointFn_apply, pointFn_apply]
  split_ifs <;> simp

/-- **PCG correctness.** Every expanded pair of seeds is a valid subfield VOLE correlation
`w = (H e) · Δ + v`, hence a valid `ZMod 2` VOLE correlation in each coordinate of `Δ`. -/
theorem pcgVOLE_valid {G : List Bool → List Bool} {lam M d κ t : ℕ}
    (H : Matrix (Fin M) (Fin d → Bool) (ZMod 2)) {s₀ : SenderSeed d κ t}
    {s₁ : ReceiverSeed d κ t} (hs : (s₀, s₁) ∈ (ProbComp.eval (pcgVOLEGen G lam d κ t)).support) :
    (pcgVOLEExpand G lam H s₀ s₁).Valid ∧ ∀ i, ((pcgVOLEExpand G lam H s₀ s₁).toVOLE i).Valid := by
  have hv : (pcgVOLEExpand G lam H s₀ s₁).Valid := by
    simp only [pcgVOLEGen, ProbComp.eval_bind, ProbComp.eval_pure, PMF.support_bind,
      PMF.support_pure, Set.mem_iUnion, Set.mem_singleton_iff, Prod.mk.injEq, exists_prop] at hs
    obtain ⟨α, -, Δ, -, ⟨k₀, k₁⟩, hk, rfl, rfl⟩ := hs
    intro m
    have hsum : mulVecK H (spDPFEval G lam k₀) m + mulVecK H (spDPFEval G lam k₁) m =
        (H *ᵥ sparseVec α) m • Δ := by
      calc _ = ∑ x, H m x • (spDPFEval G lam k₀ x + spDPFEval G lam k₁ x) := by
            simp [mulVecK, smul_add, Finset.sum_add_distrib]
        _ = ∑ x, H m x • (sparseVec α x • Δ) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [spDPFEval_add_eq_sparseSum hk x, sparseVec, Finset.sum_smul]
            simp only [pointFn_eq_smul _ x Δ]
        _ = _ := by simp [Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul]
    simp only [pcgVOLEExpand]
    rw [← hsum, add_comm (mulVecK H _ m), add_assoc, gf2_add_self, add_zero]
  exact ⟨hv, hv.toVOLE⟩

/-- **The sender's key hides `Δ`.** For any sparse positions `α` (known to the sender), the
sender's key for two global keys `Δ₀, Δ₁` is computationally indistinguishable: both are
indistinguishable from ideal key words (`spDPF_singleKey_indistinguishable`). Since the sender's
expansion is a deterministic function of `(α, k₀)`, its whole view hides `Δ`. -/
theorem pcgVOLE_sender_hides_delta {G : List Bool → List Bool}
    (hG : PseudorandomGenerator G (fun lam => 2 * lam + 2)) (d κ t : ℕ)
    (α : Fin t → Fin d → Bool) (Δ₀ Δ₁ : Fin κ → ZMod 2) :
    ComputationallyIndistinguishable
      (fun lam => (ProbComp.eval (spDPFGen G lam d κ t α fun _ => Δ₀)).map
        fun p => encSpDPFKey p.1)
      (fun lam => (ProbComp.eval (spDPFGen G lam d κ t α fun _ => Δ₁)).map
        fun p => encSpDPFKey p.1) := by
  simpa using (spDPF_singleKey_indistinguishable hG d κ t false α _).trans
    (spDPF_singleKey_indistinguishable hG d κ t false α _).symm

theorem samplable_uniformGF2 (M : ℕ) :
    Samplable fun _ => (PMF.uniformOfFintype (Fin M → ZMod 2)).map encGF2 := by
  refine ⟨fun _ => BitString.sampleList M, ComputableInPolyTime.sampleList (by fun_prop),
    Filter.Eventually.of_forall fun _ => ?_⟩
  rw [BitString.eval_sampleList, BitString.uniformList,
    ← Cslib.Probability.PMF.uniformOfFintype_map_equiv
      (Equiv.piCongrRight fun _ : Fin M => zmodBoolEquiv), PMF.map_comp]
  rfl

/-- The receiver's view together with the sender's output `u = H e`: the receiver's key and the
encoding of `u`, for uniform sparse positions and a fixed global key `Δ`. -/
noncomputable def pcgReceiverRealLaw (G : List Bool → List Bool) (lam d κ t : ℕ) {M : ℕ}
    (H : Matrix (Fin M) (Fin d → Bool) (ZMod 2)) (Δ : Fin κ → ZMod 2) : PMF (List Bool) :=
  (PMF.uniformOfFintype (Fin t → Fin d → Bool)).bind fun α =>
    (ProbComp.eval (spDPFGen G lam d κ t α fun _ => Δ)).map
      fun p => encSpDPFKey p.2 ++ encGF2 (H *ᵥ sparseVec α)

/-- The ideal counterpart: an ideal receiver key word and an independent uniform `u`. -/
noncomputable def pcgReceiverIdealLaw (d κ t M lam : ℕ) : PMF (List Bool) :=
  appendLaw (spDPFIdealLaw d κ t lam true) ((PMF.uniformOfFintype (Fin M → ZMod 2)).map encGF2)

/-- **The receiver learns nothing about `u`.** Under a PRG and dual LPN for `(H, sparseLaw)`, the
receiver's key together with the sender's output `u = H e` is indistinguishable from an ideal key
word and a uniform `u`: first `spDPF_singleKey_indistinguishable` for each `α`, then dual LPN. -/
theorem pcgVOLE_receiver_secure {G : List Bool → List Bool}
    (hG : PseudorandomGenerator G (fun lam => 2 * lam + 2)) {M d κ t : ℕ}
    (H : Matrix (Fin M) (Fin d → Bool) (ZMod 2)) (hLPN : DualLPN H (sparseLaw d t))
    (Δ : Fin κ → ZMod 2) :
    ComputationallyIndistinguishable (fun lam => pcgReceiverRealLaw G lam d κ t H Δ)
      (fun lam => pcgReceiverIdealLaw d κ t M lam) := by
  have hA : ∀ α : Fin t → Fin d → Bool, ComputationallyIndistinguishable
      (fun lam => (ProbComp.eval (spDPFGen G lam d κ t α fun _ => Δ)).map
        fun p => encSpDPFKey p.2 ++ encGF2 (H *ᵥ sparseVec α))
      (fun lam => appendLaw (spDPFIdealLaw d κ t lam true)
        (PMF.pure (encGF2 (H *ᵥ sparseVec α)))) := by
    intro α
    have h := ci_appendLaw (samplable_spDPFKeyLaw hG.polyTime d κ t α (fun _ => Δ) true)
      (samplable_const _) (spDPF_singleKey_indistinguishable hG d κ t true α (fun _ => Δ))
      (ComputationallyIndistinguishable.refl fun _ => PMF.pure (encGF2 (H *ᵥ sparseVec α)))
    simpa [appendLaw, PMF.map, Function.comp_def] using h
  have hB := ci_bind_of_finite (PMF.uniformOfFintype (Fin t → Fin d → Bool)) hA
  have hC : ∀ lam, ((PMF.uniformOfFintype (Fin t → Fin d → Bool)).bind fun α =>
      appendLaw (spDPFIdealLaw d κ t lam true) (PMF.pure (encGF2 (H *ᵥ sparseVec α)))) =
      appendLaw (spDPFIdealLaw d κ t lam true) ((dualLPNReal H (sparseLaw d t)).map encGF2) := by
    intro lam
    simp only [appendLaw, dualLPNReal, sparseLaw, PMF.map, PMF.pure_bind, PMF.bind_bind,
      Function.comp_def]
    exact PMF.bind_comm _ _ _
  simp only [hC] at hB
  exact hB.trans (ci_appendLaw (samplable_spDPFIdealLaw hG.polyTime d κ t true)
    (samplable_uniformGF2 M) (ComputationallyIndistinguishable.refl _) hLPN)

/-! ### Silent random OT from subfield VOLE -/

section SilentROT

variable {M κ : ℕ} {L : Type}

/-- The silent ROT sender, holding the VOLE receiver's `(Δ, w)`, outputs the pads
`(H_cr m (w m), H_cr m (w m + Δ))`. -/
def silentROTSender (Hcr : Fin M → (Fin κ → ZMod 2) → L) (c : SubfieldVOLE M κ) :
    Fin M → L × L :=
  fun m => (Hcr m (c.w m), Hcr m (c.w m + c.delta))

/-- The silent ROT receiver, holding the VOLE sender's `(u, v)`, outputs `H_cr m (v m)`, the pad
selected by its choice bit `u m`. -/
def silentROTReceiver (Hcr : Fin M → (Fin κ → ZMod 2) → L) (c : SubfieldVOLE M κ) : Fin M → L :=
  fun m => Hcr m (c.v m)

/-- The pad the receiver did not choose. -/
def silentROTUnchosen (Hcr : Fin M → (Fin κ → ZMod 2) → L) (c : SubfieldVOLE M κ) : Fin M → L :=
  fun m => if c.u m = 1 then (silentROTSender Hcr c m).1 else (silentROTSender Hcr c m).2

theorem zmod2_eq_zero_or_eq_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

/-- **Silent ROT correctness**: the receiver obtains the pad indexed by its choice bit. -/
theorem silentROT_correct (Hcr : Fin M → (Fin κ → ZMod 2) → L) {c : SubfieldVOLE M κ}
    (hc : c.Valid) (m : Fin M) :
    silentROTReceiver Hcr c m =
      if c.u m = 1 then (silentROTSender Hcr c m).2 else (silentROTSender Hcr c m).1 := by
  simp only [silentROTReceiver, silentROTSender, hc m]
  rcases zmod2_eq_zero_or_eq_one (c.u m) with h | h <;> rw [h]
  · simp
  · simp only [one_smul, ite_true]
    rw [add_comm c.delta, add_assoc, gf2_add_self, add_zero]

theorem silentROTUnchosen_eq (Hcr : Fin M → (Fin κ → ZMod 2) → L) {c : SubfieldVOLE M κ}
    (hc : c.Valid) (m : Fin M) : silentROTUnchosen Hcr c m = Hcr m (c.v m + c.delta) := by
  simp only [silentROTUnchosen, silentROTSender, hc m]
  rcases zmod2_eq_zero_or_eq_one (c.u m) with h | h <;> rw [h]
  · simp
  · simp [add_comm]

/-- The VOLE correlation with given `u`, `v` and `Δ`. -/
def subfieldVOLESample (u : Fin M → ZMod 2) (v : Fin M → Fin κ → ZMod 2)
    (Δ : Fin κ → ZMod 2) : SubfieldVOLE M κ :=
  ⟨u, v, Δ, fun m => u m • Δ + v m⟩

theorem silentROTUnchosen_sample (Hcr : Fin M → (Fin κ → ZMod 2) → L) (u : Fin M → ZMod 2)
    (v : Fin M → Fin κ → ZMod 2) (Δ : Fin κ → ZMod 2) :
    silentROTUnchosen Hcr (subfieldVOLESample u v Δ) = fun m => Hcr m (v m + Δ) :=
  funext fun m => silentROTUnchosen_eq Hcr (fun _ => rfl) m

theorem subfieldVOLESample_valid (u : Fin M → ZMod 2) (v : Fin M → Fin κ → ZMod 2)
    (Δ : Fin κ → ZMod 2) : (subfieldVOLESample u v Δ).Valid := fun _ => rfl

/-- The ideal subfield VOLE correlation: `u`, `v` and `Δ` uniform and independent. -/
noncomputable def subfieldVOLEIdeal (M κ : ℕ) : PMF (SubfieldVOLE M κ) :=
  (PMF.uniformOfFintype (Fin M → ZMod 2)).bind fun u =>
    (PMF.uniformOfFintype (Fin M → Fin κ → ZMod 2)).bind fun v =>
      (PMF.uniformOfFintype (Fin κ → ZMod 2)).map fun Δ => subfieldVOLESample u v Δ

/-- The receiver's view `(u, v)` and the unchosen pads. -/
abbrev ROTView (M κ : ℕ) (L : Type) :=
  (Fin M → ZMod 2) × (Fin M → Fin κ → ZMod 2) × (Fin M → L)

/-- The real sender-privacy game: the receiver's view with the unchosen pads. -/
noncomputable def silentROTPrivacyReal (Hcr : Fin M → (Fin κ → ZMod 2) → L)
    (D : ROTView M κ L → ProbComp Bool) : Game :=
  (subfieldVOLEIdeal M κ).bind fun c => ProbComp.eval (D (c.u, c.v, silentROTUnchosen Hcr c))

/-- The ideal sender-privacy game: the receiver's view with uniform pads. -/
noncomputable def silentROTPrivacyIdeal [Fintype L] [Nonempty L]
    (D : ROTView M κ L → ProbComp Bool) : Game :=
  (subfieldVOLEIdeal M κ).bind fun c =>
    (PMF.uniformOfFintype (Fin M → L)).bind fun r => ProbComp.eval (D (c.u, c.v, r))

/-- The correlation-robustness adversary: sample the independent choice bits and run `D`. -/
noncomputable def silentROTCRAdversary (D : ROTView M κ L → ProbComp Bool) :
    CorrelationRobust.Adversary M (Fin κ → ZMod 2) L :=
  fun p => do
    let u ← ProbComp.uniform (Fin M → ZMod 2)
    D (u, p.1, p.2)

/-- **Silent ROT sender privacy.** Given the receiver's VOLE share `(u, v)`, the unchosen pads
`H_cr m (v m + Δ)` are indistinguishable from uniform, with advantage at most the
correlation-robustness advantage of `H_cr`. -/
theorem silentROT_sender_privacy_le [Fintype L] [Nonempty L]
    (Hcr : Fin M → (Fin κ → ZMod 2) → L) (D : ROTView M κ L → ProbComp Bool) :
    Game.advantage (silentROTPrivacyReal Hcr D) (silentROTPrivacyIdeal D) ≤
      CorrelationRobust.advantage Hcr (silentROTCRAdversary D) := by
  have hreal : silentROTPrivacyReal Hcr D = CorrelationRobust.realGame Hcr
      (silentROTCRAdversary D) := by
    simp only [silentROTPrivacyReal, CorrelationRobust.realGame, silentROTCRAdversary,
      subfieldVOLEIdeal, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind, PMF.bind_map,
      Function.comp_def, silentROTUnchosen_sample]
    simp only [subfieldVOLESample]
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin M → ZMod 2))
      (PMF.uniformOfFintype (Fin M → Fin κ → ZMod 2))]
    simp only [PMF.bind_comm (PMF.uniformOfFintype (Fin M → ZMod 2))
      (PMF.uniformOfFintype (Fin κ → ZMod 2))]
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin M → Fin κ → ZMod 2))
      (PMF.uniformOfFintype (Fin κ → ZMod 2))]
  have hideal : silentROTPrivacyIdeal D = CorrelationRobust.idealGame
      (silentROTCRAdversary D) := by
    simp only [silentROTPrivacyIdeal, CorrelationRobust.idealGame, silentROTCRAdversary,
      subfieldVOLEIdeal, ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_bind, PMF.bind_map,
      Function.comp_def, subfieldVOLESample, PMF.bind_const]
    rw [PMF.bind_comm (PMF.uniformOfFintype (Fin M → ZMod 2))
      (PMF.uniformOfFintype (Fin M → Fin κ → ZMod 2))]
    simp only [PMF.bind_comm (PMF.uniformOfFintype (Fin M → ZMod 2))
      (PMF.uniformOfFintype (Fin M → L))]
  rw [hreal, hideal]

end SilentROT

/-! ### Non-vacuity: `d = 2`, `t = 2`, `M = 2`, `κ = 2` -/

/-- The compression matrix whose columns are the four points of `{0,1}^2` themselves. -/
def toyH : Matrix (Fin 2) (Fin 2 → Bool) (ZMod 2) := fun m x => zmodOfBool (x m)

theorem toyH_mulVec_pointFn (x : Fin 2 → Bool) :
    toyH *ᵥ pointFn x (1 : ZMod 2) = fun m => zmodOfBool (x m) := by
  funext m
  simp [Matrix.mulVec, dotProduct, pointFn_apply, toyH]

/-- Dual LPN holds for the toy code and two regular noise positions: the syndrome is exactly
uniform. -/
theorem toyH_dualLPN : DualLPN toyH (sparseLaw 2 2) := by
  have hb : Function.Bijective fun x : Fin 2 → Bool => toyH *ᵥ pointFn x (1 : ZMod 2) := by
    have he : (fun x : Fin 2 → Bool => toyH *ᵥ pointFn x (1 : ZMod 2)) =
        (Equiv.piCongrRight fun _ : Fin 2 => zmodBoolEquiv.symm) := funext toyH_mulVec_pointFn
    rw [he]
    exact Equiv.bijective _
  have h := dualLPNReal_sparseLaw_eq_uniform (t := 1) toyH hb
  rw [DualLPN, h]
  exact ComputationallyIndistinguishable.refl _

/-- Non-vacuity of correctness: the toy PCG has seeds, their expansion is a valid subfield VOLE
correlation, and the derived silent ROT is correct for every hash family. -/
example : ∃ s ∈ (ProbComp.eval (pcgVOLEGen toyDoubling 4 2 2 2)).support,
    (pcgVOLEExpand toyDoubling 4 toyH s.1 s.2).Valid ∧
      (∀ i, ((pcgVOLEExpand toyDoubling 4 toyH s.1 s.2).toVOLE i).Valid) ∧
      ∀ (Hcr : Fin 2 → (Fin 2 → ZMod 2) → Bool) (m : Fin 2),
        silentROTReceiver Hcr (pcgVOLEExpand toyDoubling 4 toyH s.1 s.2) m =
          if (pcgVOLEExpand toyDoubling 4 toyH s.1 s.2).u m = 1 then
            (silentROTSender Hcr (pcgVOLEExpand toyDoubling 4 toyH s.1 s.2) m).2
          else (silentROTSender Hcr (pcgVOLEExpand toyDoubling 4 toyH s.1 s.2) m).1 := by
  obtain ⟨s, hs⟩ := (ProbComp.eval (pcgVOLEGen toyDoubling 4 2 2 2)).support_nonempty
  have hv := pcgVOLE_valid toyH (s₀ := s.1) (s₁ := s.2) hs
  exact ⟨s, hs, hv.1, hv.2, fun Hcr m => silentROT_correct Hcr hv.1 m⟩

/-- Non-vacuity of receiver security: for the toy code its dual-LPN hypothesis holds, so receiver
security follows from the PRG alone. -/
example {G : List Bool → List Bool} (hG : PseudorandomGenerator G (fun lam => 2 * lam + 2))
    (Δ : Fin 2 → ZMod 2) :
    ComputationallyIndistinguishable (fun lam => pcgReceiverRealLaw G lam 2 2 2 toyH Δ)
      (fun lam => pcgReceiverIdealLaw 2 2 2 2 lam) :=
  pcgVOLE_receiver_secure hG toyH toyH_dualLPN Δ

end PaperLib.InformationTheory.Cryptography.FunctionSecretSharing
