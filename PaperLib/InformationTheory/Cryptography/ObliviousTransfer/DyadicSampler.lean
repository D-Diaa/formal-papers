/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import CslibFrontier.Computability.Probabilistic.PPT.Capture

import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Fixed dyadic samples before strict PPT programs

A finite distribution is *dyadic of precision `K`* when every mass is an integer multiple of
`2⁻ᴷ`. Such a distribution is the image of the uniform distribution on `K` fair bits under a
fixed lookup table, so a strict probabilistic polynomial-time (PPT) program may be prefixed by a
sample from a fixed (input-independent) dyadic distribution without leaving the class: the
machine flips `K` fair coins and dispatches, through a fixed finite decision tree, to the branch
selected by the table.

## Main definitions

* `IsDyadicPMF p K`: every mass of `p` is an integer multiple of `2⁻ᴷ`.

## Main results

* `IsDyadicPMF.mono`, `isDyadicPMF_pure`, `IsDyadicPMF.map`, `IsDyadicPMF.bind`: closure rules.
* `IsDyadicPMF.finite_support`: dyadic distributions have finite support.
* `isDyadicPMF_uniformOfFintype`, `isDyadicPMF_eval_uniform`: uniform distributions on types of
  cardinality `2 ^ k` are dyadic of precision `k`.
* `isPPTOn_bind_dyadic`: a fixed dyadic sample followed by strict PPT branches is strict PPT.
-/

public section

namespace PaperLib.InformationTheory.Cryptography.ObliviousTransfer

open Cslib Cslib.Probability Turing.MultiTapeTM

/-- All masses are integer multiples of `2⁻ᴷ`. -/
def IsDyadicPMF {β : Type} (p : PMF β) (K : ℕ) : Prop :=
  ∀ b, ∃ c : ℕ, p b = (c : ENNReal) / 2 ^ K

section Dyadic

variable {β γ : Type}

private theorem two_pow_ne_zero (K : ℕ) : (2 : ENNReal) ^ K ≠ 0 :=
  pow_ne_zero _ two_ne_zero

private theorem two_pow_ne_top (K : ℕ) : (2 : ENNReal) ^ K ≠ ⊤ :=
  ENNReal.pow_ne_top ENNReal.ofNat_ne_top

/-- A finite sum of integer multiples of `2⁻ᴷ` is an integer multiple of `2⁻ᴷ`. -/
private theorem exists_tsum_eq_div {q : β → ENNReal} {K : ℕ}
    (hq : ∀ b, ∃ c : ℕ, q b = (c : ENNReal) / 2 ^ K) (hfin : (Function.support q).Finite) :
    ∃ c : ℕ, ∑' b, q b = (c : ENNReal) / 2 ^ K := by
  choose c hc using hq
  refine ⟨∑ b ∈ hfin.toFinset, c b, ?_⟩
  rw [tsum_eq_sum (s := hfin.toFinset) (fun b hb => by simpa using hb)]
  simp only [hc, ENNReal.div_eq_inv_mul, ← Finset.mul_sum, Nat.cast_sum]

/-- Dyadic precision can always be increased. -/
theorem IsDyadicPMF.mono {p : PMF β} {K K' : ℕ} (h : IsDyadicPMF p K) (hK : K ≤ K') :
    IsDyadicPMF p K' := by
  intro b
  obtain ⟨c, hc⟩ := h b
  refine ⟨c * 2 ^ (K' - K), ?_⟩
  rw [hc, ← Nat.add_sub_cancel' hK, pow_add, Nat.add_sub_cancel_left, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, ENNReal.mul_div_mul_right _ _ (two_pow_ne_zero _)
      (two_pow_ne_top _)]

/-- Point masses are dyadic of precision `0`. -/
theorem isDyadicPMF_pure (b : β) : IsDyadicPMF (PMF.pure b) 0 := by
  classical
  intro b'
  refine ⟨if b' = b then 1 else 0, ?_⟩
  by_cases h : b' = b <;> simp [h, PMF.pure_apply]

/-- A dyadic distribution of precision `K` has at most `2 ^ K` support points. -/
theorem IsDyadicPMF.finite_support {p : PMF β} {K : ℕ} (h : IsDyadicPMF p K) :
    p.support.Finite := by
  by_contra hinf
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (2 ^ K + 1)
  have hle : ∑ b ∈ s, p b ≤ 1 := (sum_le_tsum s).trans_eq p.tsum_coe
  have hge : ∀ b ∈ s, (1 : ENNReal) / 2 ^ K ≤ p b := by
    intro b hb
    obtain ⟨c, hc⟩ := h b
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact (PMF.mem_support_iff p b).1 (hs hb) (by simp [hc])
    rw [hc]
    exact ENNReal.div_le_div_right (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2 hc0)) _
  have := (Finset.card_nsmul_le_sum s _ _ hge).trans hle
  rw [hcard, nsmul_eq_mul, ← mul_div_assoc, mul_one,
    ENNReal.div_le_iff (two_pow_ne_zero K) (two_pow_ne_top K), one_mul] at this
  have : 2 ^ K + 1 ≤ 2 ^ K := by exact_mod_cast this
  omega

/-- Sequencing adds dyadic precisions. -/
theorem IsDyadicPMF.bind {p : PMF β} {f : β → PMF γ} {K₁ K₂ : ℕ} (hp : IsDyadicPMF p K₁)
    (hf : ∀ b ∈ p.support, IsDyadicPMF (f b) K₂) : IsDyadicPMF (p.bind f) (K₁ + K₂) := by
  intro g
  rw [PMF.bind_apply]
  refine exists_tsum_eq_div (fun b => ?_) (hp.finite_support.subset fun b hb => ?_)
  · by_cases hb : b ∈ p.support
    · obtain ⟨c, hc⟩ := hp b
      obtain ⟨d, hd⟩ := hf b hb g
      refine ⟨c * d, ?_⟩
      rw [hc, hd, pow_add, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (Or.inl (two_pow_ne_zero _)) (Or.inl (two_pow_ne_top _))]
      ring
    · refine ⟨0, ?_⟩
      simp [(PMF.apply_eq_zero_iff p b).2 hb]
  · exact (PMF.mem_support_iff p b).2 (left_ne_zero_of_mul hb)

/-- Pushforward preserves dyadic precision. -/
theorem IsDyadicPMF.map {p : PMF β} {K : ℕ} (h : IsDyadicPMF p K) (f : β → γ) :
    IsDyadicPMF (p.map f) K := by
  have := h.bind (f := fun b => PMF.pure (f b)) (K₂ := 0) fun b _ => isDyadicPMF_pure (f b)
  rw [← PMF.bind_pure_comp]
  exact this

/-- The uniform distribution on a type of cardinality `2 ^ k` is dyadic of precision `k`. -/
theorem isDyadicPMF_uniformOfFintype {β : Type} [Fintype β] [Nonempty β] {k : ℕ}
    (hk : Fintype.card β = 2 ^ k) : IsDyadicPMF (PMF.uniformOfFintype β) k := by
  intro b
  refine ⟨1, ?_⟩
  simp [PMF.uniformOfFintype_apply, hk, one_div]

/-- Uniform sampling from a type of cardinality `2 ^ k` is dyadic of precision `k`. -/
theorem isDyadicPMF_eval_uniform {β : Type} [Fintype β] [Nonempty β] {k : ℕ}
    (hk : Fintype.card β = 2 ^ k) : IsDyadicPMF (ProbComp.eval (ProbComp.uniform β)) k := by
  rw [ProbComp.eval_uniform]
  exact isDyadicPMF_uniformOfFintype hk

/-- A dyadic distribution of precision `K` is the image of `K` uniform fair bits under a lookup
table with values in its support. -/
private theorem exists_lookup {β : Type} {p : PMF β} {K : ℕ} (h : IsDyadicPMF p K) :
    ∃ L : (Fin K → Bool) → β, (∀ s, L s ∈ p.support) ∧
      (PMF.uniformOfFintype (Fin K → Bool)).map L = p := by
  classical
  have : Fintype p.support := h.finite_support.fintype
  obtain ⟨c, hc⟩ : ∃ c : β → ℕ, ∀ b, p b = (c b : ENNReal) / 2 ^ K :=
    ⟨fun b => (h b).choose, fun b => (h b).choose_spec⟩
  have hsum : ∑ v : p.support, c v = 2 ^ K := by
    have h1 : ∑ v : p.support, p v = 1 := by
      rw [← p.tsum_coe, ← tsum_subtype_eq_of_support_subset (s := p.support) subset_rfl,
        tsum_fintype]
    simp only [hc, ENNReal.div_eq_inv_mul, ← Finset.mul_sum] at h1
    rw [← ENNReal.div_eq_inv_mul, ENNReal.div_eq_one_iff (two_pow_ne_zero K)
      (two_pow_ne_top K)] at h1
    exact_mod_cast h1
  have hcard : Fintype.card (Fin K → Bool) = Fintype.card (Σ v : p.support, Fin (c v)) := by
    simp [hsum]
  let e := Fintype.equivOfCardEq hcard
  have : Nonempty (Σ v : p.support, Fin (c v)) := ⟨e fun _ => false⟩
  refine ⟨fun s => (e s).1.1, fun s => (e s).1.2, ?_⟩
  have hmap : (PMF.uniformOfFintype (Fin K → Bool)).map e = PMF.uniformOfFintype _ :=
    Cslib.Probability.PMF.uniformOfFintype_map_equiv e
  calc (PMF.uniformOfFintype (Fin K → Bool)).map (fun s => (e s).1.1)
      = ((PMF.uniformOfFintype (Fin K → Bool)).map e).map (fun x => x.1.1) := by
        rw [PMF.map_comp]; rfl
    _ = p := by
      rw [hmap]
      ext b
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_sigma]
      simp only [PMF.uniformOfFintype_apply, ← hcard]
      by_cases hb : b ∈ p.support
      · rw [Finset.sum_eq_single ⟨b, hb⟩ (fun v _ hv => by
          simp [show b ≠ v.1 from fun h => hv (Subtype.ext h.symm)]) (by simp)]
        simp [hc b, ENNReal.div_eq_inv_mul, mul_comm]
      · rw [(PMF.apply_eq_zero_iff p b).2 hb]
        refine Finset.sum_eq_zero fun v _ => ?_
        simp [show b ≠ v.1 from fun h => hb (h ▸ v.2)]

variable {α γ : Type} {input : α ↪ List Bool} {output : γ ↪ List Bool}

private theorem uniformOfFintype_eq_pure_default {σ : Type} [Fintype σ] [Unique σ] :
    PMF.uniformOfFintype σ = PMF.pure default := by
  ext x
  simp [PMF.uniformOfFintype_apply, PMF.pure_apply, Unique.eq_default x]

/-- Uniform `K + 1` bits are a uniform first bit followed by `K` uniform bits. -/
private theorem uniformOfFintype_bool_bind_cons {K : ℕ} (F : (Fin (K + 1) → Bool) → PMF γ) :
    ((PMF.uniformOfFintype Bool).bind fun b =>
      (PMF.uniformOfFintype (Fin K → Bool)).bind fun t => F (Fin.cons b t)) =
    (PMF.uniformOfFintype (Fin (K + 1) → Bool)).bind F := by
  ext x
  simp only [PMF.bind_apply, tsum_fintype, PMF.uniformOfFintype_apply]
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  simp only [Finset.mul_sum, ← mul_assoc]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
  congr 1
  rw [Fintype.card_bool, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_fin]
  push_cast
  rw [pow_succ, ENNReal.mul_inv (Or.inl (two_pow_ne_zero _)) (Or.inl (two_pow_ne_top _)),
    mul_comm]

/-- Branching on `K` fair bits through a fixed decision tree of strict PPT programs is strict
PPT, with the averaged distribution. -/
private theorem exists_isPPTOn_uniform_bind (K : ℕ) :
    ∀ B : (Fin K → Bool) → α → ProbComp γ, (∀ s, IsPPTOn input output (B s)) →
    ∃ prog : α → ProbComp γ, IsPPTOn input output prog ∧ ∀ a, ProbComp.eval (prog a) =
      (PMF.uniformOfFintype (Fin K → Bool)).bind fun s => ProbComp.eval (B s a) := by
  induction K with
  | zero =>
    intro B hB
    refine ⟨B default, hB _, fun a => ?_⟩
    rw [uniformOfFintype_eq_pure_default, PMF.pure_bind]
    exact congrArg (fun s => ProbComp.eval (B s a)) (Subsingleton.elim _ _)
  | succ K ih =>
    intro B hB
    obtain ⟨progT, hT, eT⟩ := ih (fun t => B (Fin.cons true t)) fun t => hB _
    obtain ⟨progF, hF, eF⟩ := ih (fun t => B (Fin.cons false t)) fun t => hB _
    refine ⟨fun a => do
      let b ← ProbComp.uniform Bool
      if b then progT a else progF a, ?_, fun a => ?_⟩
    · refine (isPPTOn_uniform_bool input).bind_with ?_
      exact IsPPTOn.cond (condition := fun pr : α × Bool => pr.2)
        (ComputableInPolyTime.snd' ComputableInPolyTime.id')
        (hT.preprocess (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
        (hF.preprocess (ComputableInPolyTime.fst' ComputableInPolyTime.id'))
    · rw [← uniformOfFintype_bool_bind_cons]
      simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
      congr 1
      funext b
      cases b <;> simp [eT, eF]

/-- **Fixed dyadic prefix.** A sample from a fixed dyadic distribution followed by strict PPT
branches is strict PPT. No encoding of the sampled type is needed: the machine flips `K` fair
coins and dispatches through a fixed lookup table. -/
theorem isPPTOn_bind_dyadic {α β γ : Type} {input : α ↪ List Bool} {output : γ ↪ List Bool}
    (p : ProbComp β) {K : ℕ} (hp : IsDyadicPMF (ProbComp.eval p) K)
    {branch : β → α → ProbComp γ}
    (hb : ∀ v ∈ (ProbComp.eval p).support, IsPPTOn input output (branch v)) :
    IsPPTOn input output (fun a => p >>= fun v => branch v a) := by
  obtain ⟨L, hLs, hL⟩ := exists_lookup hp
  obtain ⟨prog, hprog, heval⟩ :=
    exists_isPPTOn_uniform_bind K (fun s => branch (L s)) fun s => hb _ (hLs s)
  refine hprog.congr fun a => ?_
  rw [heval, ProbComp.eval_bind, ← hL, PMF.bind_map]
  rfl

/-- Non-vacuity: a fair coin followed by returning it is strict PPT through the dyadic prefix. -/
example : IsPPTOn encBool encBool (fun _ : Bool => ProbComp.uniform Bool >>= fun v => pure v) :=
  isPPTOn_bind_dyadic (ProbComp.uniform Bool) (K := 1)
    (isDyadicPMF_eval_uniform (by simp)) fun v _ => (ComputableInPolyTime.const v).isPPTOn

end Dyadic

end PaperLib.InformationTheory.Cryptography.ObliviousTransfer
