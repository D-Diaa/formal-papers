module

public import PaperLib.Computability.AlgorithmicRandomness.Relativized.KolmogorovLoveland
public import PaperLib.Computability.AlgorithmicRandomness.Relativized.KolmogorovLovelandInvariance
public import PaperLib.Computability.AlgorithmicRandomness.Relativized.VanLambalgen

import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Right-Shift, Generalized-Join Equivalence, and Join Theorem for Kolmogorov–Loveland Randomness

This module establishes right-shift invariance, generalized-join equivalences, and the relativized
Merkle–Miller–Nies–Reimann–Stephan generalized-join theorem for Kolmogorov–Loveland randomness
($\mathrm{KLR}^O$):

- `PaperLib.Computability.IsKLRandomIn.of_shift`, `PaperLib.Computability.isKLRandomIn_shift_iff`,
  `PaperLib.Computability.isKLRandomIn_shift_add_iff`: right and arbitrary constant coordinate
  shifts
  preserve `IsKLRandomIn O`.
- `PaperLib.Computability.IsKLRandomIn.generalizedJoin_of_finite_compl`,
  `PaperLib.Computability.isKLRandomIn_generalizedJoin_iff`: for any infinite computable set `Z :
  Set ℕ`,
  `IsKLRandomIn X (generalizedJoin Z A B)` reduces to `IsKLRandomIn X B` when `Zᶜ` is finite and
  to `IsKLRandomIn X (joinSeq A B)` when `Zᶜ` is infinite.
- `PaperLib.Computability.IsKLRandomIn.joinSeq_of_klRandomIn_joinSeq`,
  `PaperLib.Computability.IsKLRandomIn.generalizedJoin_of_klRandomIn_joinSeq`,
  `PaperLib.Computability.IsKLRandom.joinSeq_of_klRandomIn`,
  `PaperLib.Computability.exists_isKLRandomIn_joinSeq`,
  `PaperLib.Computability.exists_isKLRandom_joinSeq`,
  `PaperLib.Computability.not_isKLRandomIn_joinSeq_self`: relativized
  Merkle–Miller–Nies–Reimann–Stephan
  join theorems and separation witnesses (`KolmogorovLovelandJoin.tex`, `\label{sec:kl-join}`,
  `\label{prop:kl-shift-and-genjoin}`, `\label{thm:kl-mmnrs-join}`).
-/

public section

open _root_.Computability

namespace PaperLib.Computability

open Encodable

section OracleRecursionCombinators

private lemma computableIn_of_eq {α β : Type*} [Primcodable α] [Primcodable β]
    {O : Set (ℕ →. ℕ)} {f g : α → β} (hf : ComputableIn O f) (H : ∀ a, f a = g a) :
    ComputableIn O g :=
  RecursiveIn.of_eq hf fun a ↦ congrArg Part.some (H a)

private lemma recursiveIn_comp_computableIn {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {O : Set (ℕ →. ℕ)} {f : β →. γ} {g : α → β}
    (hf : RecursiveIn O f) (hg : ComputableIn O g) :
    RecursiveIn O (fun a ↦ f (g a)) := by
  refine (Nat.RecursiveIn.comp hf hg).of_eq fun n ↦ ?_
  cases decode (α := α) n <;> simp [Encodable.encodek]

private lemma nat_partrec_ofOption {f : ℕ → Option ℕ} (hf : Primrec f) :
    Nat.Partrec (fun n ↦ (f n : Part ℕ)) :=
  (Partrec.nat_iff.1 (Computable.ofOption hf.to_comp)).of_eq fun n ↦ by cases f n <;> simp

private lemma recursiveIn_bind {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {O : Set (ℕ →. ℕ)} {f : α →. β} {g : α → β →. γ}
    (hf : RecursiveIn O f) (hg : RecursiveIn₂ O g) :
    RecursiveIn O (fun a ↦ (f a).bind (g a)) := by
  have hfNat : Nat.RecursiveIn O
      (fun n ↦ Part.bind (decode (α := α) n) fun a ↦ (f a).map encode) := hf
  let decAB : ℕ → Option ℕ := fun m ↦
    (decode (α := α) m.unpair.1).bind fun a ↦
      (decode (α := β) m.unpair.2).map fun b ↦ encode (a, b)
  have hdecAB : Primrec decAB :=
    Primrec.option_bind (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.option_map (Primrec.decode.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))
        (Primrec.encode.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)).to₂).to₂
  have hgNat : Nat.RecursiveIn O
      (fun m ↦ (decAB m : Part ℕ).bind fun k ↦
        Part.bind (decode (α := α × β) k) fun (p : α × β) ↦ (g p.1 p.2).map encode) :=
    Nat.RecursiveIn.comp hg (nat_partrec_ofOption hdecAB).recursiveIn
  let optLeft : ℕ → Option ℕ := fun n ↦ (decode (α := α) n).map encode
  have hoptLeft : Primrec optLeft := Primrec.option_map Primrec.decode
    (Primrec.encode.comp Primrec.snd).to₂
  have hpair : Nat.RecursiveIn O
      (fun n ↦ Nat.pair <$> (optLeft n : Part ℕ) <*>
        (Part.bind (decode (α := α) n) fun a ↦ (f a).map encode)) :=
    Nat.RecursiveIn.pair (nat_partrec_ofOption hoptLeft).recursiveIn hfNat
  refine (Nat.RecursiveIn.comp hgNat hpair).of_eq fun n ↦ ?_
  by_cases hdec : decode (α := α) n = none
  · have h1 : (optLeft n : Part ℕ) = Part.none ∧
        ((decode (α := α) n : Option α) : Part α) = Part.none :=
      ⟨by dsimp only [optLeft]; rw [hdec]; rfl, by rw [hdec]; rfl⟩
    have hpair_none : Nat.pair <$> (optLeft n : Part ℕ) <*>
        (Part.bind (decode (α := α) n : Part α) fun a ↦ (f a).map encode) = Part.none := by
      rw [h1.1]; simp [Seq.seq]
    change ((Nat.pair <$> (optLeft n : Part ℕ) <*>
        (Part.bind (decode (α := α) n : Part α) fun a ↦ (f a).map encode)).bind _) =
      (Part.bind (decode (α := α) n : Part α) fun a ↦ ((f a).bind (g a)).map encode)
    rw [hpair_none, h1.2, Part.bind_none, Part.bind_none]
  · obtain ⟨a, hdec⟩ := Option.ne_none_iff_exists'.mp hdec
    have hm1 : (optLeft n : Part ℕ) = Part.some (encode a) ∧
        (decode (α := α) n : Part α) = Part.some a :=
      ⟨by dsimp only [optLeft]; rw [hdec]; rfl, by rw [hdec]; rfl⟩
    have hm2 : (Part.bind (decode (α := α) n : Part α) fun x ↦ (f x).map encode) =
        (f a).map encode := by rw [hm1.2, Part.bind_some]
    have hrhs : (Part.bind (decode (α := α) n : Part α) fun x ↦ ((f x).bind (g x)).map encode) =
        ((f a).bind (g a)).map encode := by rw [hm1.2, Part.bind_some]
    have hpair_some : (Nat.pair <$> (optLeft n : Part ℕ) <*>
        (Part.bind (decode (α := α) n : Part α) fun a ↦ (f a).map encode)) =
        (f a).map (fun b ↦ Nat.pair (encode a) (encode b)) := by
      rw [hm1.1, hm2]
      have hmap_some : Nat.pair <$> Part.some (encode a) = Part.some (Nat.pair (encode a)) := by
        simp [Functor.map]
      change ((Nat.pair <$> Part.some (encode a)).bind fun φ ↦
          Part.map φ ((f a).map encode)) =
        (f a).map (fun b ↦ Nat.pair (encode a) (encode b))
      rw [hmap_some, Part.bind_some, Part.map_map]; rfl
    have hlhs : ((Nat.pair <$> (optLeft n : Part ℕ) <*>
        (Part.bind (decode (α := α) n : Part α) fun a ↦ (f a).map encode)).bind fun m ↦
          (decAB m : Part ℕ).bind fun k ↦
            Part.bind (decode (α := α × β) k) fun (p : α × β) ↦ (g p.1 p.2).map encode) =
        ((f a).bind (g a)).map encode := by
      rw [hpair_some]; apply Part.ext; intro c
      rw [Part.mem_bind_iff, Part.mem_map_iff]; constructor
      · rintro ⟨m, hm, hm_tail⟩
        rw [Part.mem_map_iff] at hm; obtain ⟨b, hb, rfl⟩ := hm
        rw [Part.mem_bind_iff] at hm_tail; obtain ⟨k, hk, hk_tail⟩ := hm_tail
        have hk' : (decAB (Nat.pair (encode a) (encode b)) : Part ℕ) =
            Part.some (encode (a, b)) := by simp [decAB, Nat.unpair_pair, Encodable.encodek]
        obtain rfl := Part.mem_some_iff.mp (hk' ▸ hk)
        rw [Part.mem_bind_iff] at hk_tail; obtain ⟨p, hp, hc'⟩ := hk_tail
        have hdec_p : (decode (α := α × β) (encode (a, b)) : Part (α × β)) =
            Part.some (a, b) := by simp [Encodable.encodek]
        obtain rfl := Part.mem_some_iff.mp (hdec_p ▸ hp)
        rw [Part.mem_map_iff] at hc'; obtain ⟨c', hc'', rfl⟩ := hc'
        exact ⟨c', Part.mem_bind_iff.mpr ⟨b, hb, hc''⟩, rfl⟩
      · rintro ⟨c', hc', rfl⟩
        obtain ⟨b, hb, hcb⟩ := Part.mem_bind_iff.mp hc'
        refine ⟨Nat.pair (encode a) (encode b), Part.mem_map _ hb,
          Part.mem_bind_iff.mpr ⟨encode (a, b), ?_, Part.mem_bind_iff.mpr ⟨(a, b), ?_,
            Part.mem_map encode hcb⟩⟩⟩
        · simp [decAB, Nat.unpair_pair, Encodable.encodek]
        · simp [Encodable.encodek]
    simpa [hdec] using hlhs.trans hrhs.symm

private lemma recursiveIn_map {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {O : Set (ℕ →. ℕ)} {f : α →. β} {g : α → β → γ}
    (hf : RecursiveIn O f) (hg : ComputableIn₂ O g) :
    RecursiveIn O (fun a ↦ (f a).map (g a)) :=
  (recursiveIn_bind hf hg.recursiveIn₂).of_eq fun _ ↦ Part.bind_some_eq_map _ _

private lemma recursiveIn_cond {α β : Type*} [Primcodable α] [Primcodable β] [Inhabited α]
    {O : Set (ℕ →. ℕ)} {c : α → Bool} {f g : α →. β}
    (hc : ComputableIn O c) (hf : RecursiveIn O f) (hg : RecursiveIn O g) :
    RecursiveIn O (fun a ↦ if c a then f a else g a) := by
  have hc' : ComputableIn O (fun n : ℕ ↦ c ((decode (α := α) n).getD default)) :=
    hc.comp (Primrec.option_getD_default.comp Primrec.decode).computableIn
  refine (Nat.RecursiveIn.cond hc' hf hg).of_eq fun n ↦ ?_
  cases hdec : decode (α := α) n with
  | none => simp
  | some a => cases hca : c a <;> simp [hca]

private lemma recursiveIn_prec {α β : Type*} [Primcodable α] [Primcodable β]
    {O : Set (ℕ →. ℕ)} {f : α →. β} {g : α → β →. β}
    (hf : RecursiveIn O f) (hg : RecursiveIn₂ O g) :
    RecursiveIn₂ O (fun a (t : ℕ) ↦ Nat.rec (f a) (fun _ ih ↦ ih.bind (g a)) t) := by
  let fNat : ℕ →. ℕ := fun n ↦ Part.bind (decode (α := α) n) fun a ↦ (f a).map encode
  let decStep : ℕ → Option ℕ := fun q ↦
    (decode (α := α) q.unpair.1).bind fun a ↦
      (decode (α := β) q.unpair.2.unpair.2).map fun b ↦ encode (a, b)
  let gStep : ℕ →. ℕ := fun q ↦
    Part.bind (decStep q : Part ℕ) fun m ↦
      Part.bind (decode (α := α × β) m : Part (α × β)) fun (p : α × β) ↦ (g p.1 p.2).map encode
  have hprimStep : Primrec decStep := by
    refine Primrec.option_bind (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair)) ?_
    exact Primrec.to₂ <| Primrec.option_map
      (Primrec.decode.comp (Primrec.snd.comp
        (Primrec.unpair.comp (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))))
      (Primrec.encode.comp (Primrec.snd.comp Primrec.fst |>.pair Primrec.snd)).to₂
  have hg_nat : Nat.RecursiveIn O gStep :=
    Nat.RecursiveIn.comp hg (nat_partrec_ofOption hprimStep).recursiveIn
  have hrec := Nat.RecursiveIn.prec hf hg_nat
  have haux : ∀ (a : α) (t : ℕ),
      Nat.rec (fNat (encode a))
        (fun y (IH : Part ℕ) ↦ IH >>= fun i ↦ gStep (Nat.pair (encode a) (Nat.pair y i))) t =
        (Nat.rec (motive := fun _ ↦ Part β) (f a) (fun _ ih ↦ ih.bind (g a)) t).map encode := by
    intro a t; induction t with
    | zero => simp [fNat, Encodable.encodek]
    | succ t ih =>
      change (Nat.rec (fNat (encode a))
          (fun y IH ↦ IH >>= fun i ↦ gStep (Nat.pair (encode a) (Nat.pair y i))) t) >>=
          (fun i ↦ gStep (Nat.pair (encode a) (Nat.pair t i))) =
        ((Nat.rec (motive := fun _ ↦ Part β) (f a) (fun _ ih ↦ ih.bind (g a)) t).bind
          (g a)).map encode
      rw [ih]; apply Part.ext; intro c
      have hsub : ((Part.map encode (Nat.rec (motive := fun _ ↦ Part β) (f a)
            (fun _ ih ↦ ih.bind (g a)) t)).bind
          fun i ↦ gStep (Nat.pair (encode a) (Nat.pair t i))) =
          (Nat.rec (motive := fun _ ↦ Part β) (f a) (fun _ ih ↦ ih.bind (g a)) t).bind
            (fun b ↦ gStep (Nat.pair (encode a) (Nat.pair t (encode b)))) := by
        apply Part.ext; intro x; rw [Part.mem_bind_iff, Part.mem_bind_iff]
        exact ⟨fun ⟨i, hi, hx⟩ ↦ let ⟨b, hb, hEq⟩ := (Part.mem_map_iff _).mp hi; ⟨b, hb, hEq ▸ hx⟩,
          fun ⟨b, hb, hx⟩ ↦ ⟨encode b, Part.mem_map _ hb, hx⟩⟩
      rw [Part.bind_eq_bind, hsub, Part.mem_bind_iff, Part.mem_map_iff]; constructor
      · rintro ⟨b, hb, hc'⟩
        have hdecS : decStep (Nat.pair (encode a) (Nat.pair t (encode b))) =
            some (encode (a, b)) := by simp [decStep, Encodable.encodek]
        rw [show gStep (Nat.pair (encode a) (Nat.pair t (encode b))) =
            (g a b).map encode from by simp [gStep, hdecS, Encodable.encodek]] at hc'
        obtain ⟨c', hc'', rfl⟩ := (Part.mem_map_iff encode).mp hc'
        exact ⟨c', Part.mem_bind_iff.mpr ⟨b, hb, hc''⟩, rfl⟩
      · rintro ⟨c', hc', rfl⟩
        have hc'_bind : c' ∈ Part.bind (Nat.rec (motive := fun _ ↦ Part β) (f a)
            (fun _ ih ↦ ih.bind (g a)) t) (fun b ↦ g a b) := hc'
        obtain ⟨b, hb, hc''⟩ := Part.mem_bind_iff.mp hc'_bind
        have hdecS : decStep (Nat.pair (encode a) (Nat.pair t (encode b))) =
            some (encode (a, b)) := by simp [decStep, Encodable.encodek]
        refine ⟨b, hb, ?_⟩
        rw [show gStep (Nat.pair (encode a) (Nat.pair t (encode b))) =
            (g a b).map encode from by simp [gStep, hdecS, Encodable.encodek]]
        exact Part.mem_map encode hc''
  let decPair : ℕ → Option ℕ := fun p ↦
    (decode (α := α × ℕ) p).map fun at_ ↦ Nat.pair (encode at_.1) at_.2
  have hprimPair : Primrec decPair :=
    Primrec.option_map Primrec.decode
      (Primrec₂.natPair.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine (Nat.RecursiveIn.comp hrec (nat_partrec_ofOption hprimPair).recursiveIn).of_eq fun p ↦ ?_
  cases hp : decode (α := α × ℕ) p with
  | none =>
    have h1 : (decPair p : Part ℕ) = Part.none := by dsimp only [decPair]; rw [hp]; rfl
    have h2 : (decode (α := α × ℕ) p : Part (α × ℕ)) = Part.none := by rw [hp]; rfl
    have hlhs : ((decPair p : Part ℕ).bind fun q ↦ match Nat.unpair q with
        | (a', n) => Nat.rec (fNat a')
            (fun y IH ↦ IH >>= fun i ↦ gStep (Nat.pair a' (Nat.pair y i))) n) = Part.none := by
      rw [h1, Part.bind_none]
    have hrhs : ((decode (α := α × ℕ) p : Part (α × ℕ)).bind fun x ↦
        (Nat.rec (motive := fun _ ↦ Part β) (f x.1) (fun _ ih ↦ ih.bind (g x.1)) x.2).map encode) =
        Part.none := by rw [h2, Part.bind_none]
    simpa [hp] using hlhs.trans hrhs.symm
  | some at_ =>
    rcases at_ with ⟨a, t⟩
    have h1 : (decPair p : Part ℕ) = Part.some (Nat.pair (encode a) t) := by
      dsimp only [decPair]; rw [hp]; rfl
    have h2 : (decode (α := α × ℕ) p : Part (α × ℕ)) = Part.some (a, t) := by rw [hp]; rfl
    have hlhs : ((decPair p : Part ℕ).bind fun q ↦ match Nat.unpair q with
        | (a', n) => Nat.rec (fNat a')
            (fun y IH ↦ IH >>= fun i ↦ gStep (Nat.pair a' (Nat.pair y i))) n) =
        Nat.rec (fNat (encode a))
          (fun y IH ↦ IH >>= fun i ↦ gStep (Nat.pair (encode a) (Nat.pair y i))) t := by
      rw [h1, Part.bind_some, Nat.unpair_pair]
    have hrhs : ((decode (α := α × ℕ) p : Part (α × ℕ)).bind fun x ↦
        (Nat.rec (motive := fun _ ↦ Part β) (f x.1) (fun _ ih ↦ ih.bind (g x.1)) x.2).map encode) =
        (Nat.rec (motive := fun _ ↦ Part β) (f a) (fun _ ih ↦ ih.bind (g a)) t).map encode := by
      rw [h2, Part.bind_some]
    simpa [hp] using hlhs.trans ((haux a t).trans hrhs.symm)

private lemma recursiveIn_rfind {α : Type*} [Primcodable α]
    {O : Set (ℕ →. ℕ)} {p : α → ℕ →. Bool} (hp : RecursiveIn₂ O p) :
    RecursiveIn O (fun a ↦ Nat.rfind (p a)) := by
  let decArg : ℕ → Option ℕ := fun q ↦
    (decode (α := α) q.unpair.1).map fun a ↦ encode (a, q.unpair.2)
  let pNat : ℕ →. ℕ := fun q ↦
    (decArg q : Part ℕ).bind fun m ↦
      Part.bind (decode (α := α × ℕ) m : Part (α × ℕ)) fun (x : α × ℕ) ↦ (p x.1 x.2).map encode
  let boolToNat : ℕ → ℕ := fun m ↦ if (decode (α := Bool) m).getD default = true then 0 else 1
  let fNat : ℕ →. ℕ := fun q ↦ (pNat q).map boolToNat
  have hprimArg : Primrec decArg :=
    Primrec.option_map (Primrec.decode.comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.encode.comp
        (Primrec.snd.pair (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)))).to₂
  have hp_nat : Nat.RecursiveIn O pNat :=
    Nat.RecursiveIn.comp hp (nat_partrec_ofOption hprimArg).recursiveIn
  have hbool : Primrec boolToNat :=
    Primrec.ite (PrimrecRel.comp Primrec.eq
      (Primrec.comp Primrec.option_getD_default Primrec.decode) (Primrec.const true))
      (Primrec.const 0) (Primrec.const 1)
  have hf : Nat.RecursiveIn O fNat := Nat.RecursiveIn.map_primrec hp_nat (Primrec.nat_iff.1 hbool)
  refine (recursiveIn_comp_computableIn (RecursiveIn.iff_nat.mpr (Nat.RecursiveIn.rfind hf))
    Primrec.encode.to_comp.computableIn).of_eq fun a ↦ ?_
  have hpred : (fun k ↦ Part.map (fun m ↦ decide (m = 0))
      (fNat (Nat.pair (encode a) k))) = p a := by
    funext k
    have hstep : fNat (Nat.pair (encode a) k) =
        Part.map (fun b : Bool ↦ if b then 0 else 1) (p a k) := by
      dsimp only [fNat, pNat, decArg, boolToNat]
      simp only [Nat.unpair_pair, Encodable.encodek, Option.map_some, Part.coe_some,
        Part.bind_some, Part.map_map]
      congr 1; funext b; simp [Encodable.encodek]
    rw [hstep, Part.map_map]; ext b
    simp only [Part.mem_map_iff, Function.comp_def]
    exact ⟨fun ⟨x, hx, hEq⟩ ↦ by subst hEq; cases x <;> simpa using hx,
      fun hb ↦ ⟨b, hb, by cases b <;> simp⟩⟩
  change Part.map encode
      (Nat.rfind fun k ↦ Part.map (fun m ↦ decide (m = 0)) (fNat (Nat.pair (encode a) k))) =
    Part.map encode (Nat.rfind (p a))
  rw [hpred]

private lemma computableIn_list_map {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] [Inhabited β] {O : Set (ℕ →. ℕ)} {f : α → β → γ} (hf : ComputableIn₂ O f) :
    ComputableIn₂ O (fun a (l : List β) ↦ l.map (f a)) := by
  have hget : Computable (fun r : (α × List β) × (ℕ × List γ) ↦
      (r.1.2[r.2.1]?).getD default) :=
    (Primrec.option_getD_default.comp
      (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.fst.comp Primrec.snd))).to_comp
  have hf₀ : ComputableIn O (fun y : α × β ↦ f y.1 y.2) := hf
  have hfa : ComputableIn O (fun r : (α × List β) × (ℕ × List γ) ↦
      f r.1.1 ((r.1.2[r.2.1]?).getD default)) :=
    (ComputableIn.comp hf₀
      ((ComputableIn.fst.comp ComputableIn.fst).pair hget.computableIn)).of_eq fun _ ↦ rfl
  have hstep : ComputableIn₂ O
      (fun (p : α × List β) (q : ℕ × List γ) ↦ q.2 ++ [f p.1 ((p.2[q.1]?).getD default)]) :=
    (ComputableIn.comp Primrec.list_concat.computableIn
      ((ComputableIn.snd.comp ComputableIn.snd).pair hfa)).of_eq fun _ ↦ rfl
  refine computableIn_of_eq (ComputableIn.nat_rec
    (Primrec.list_length.comp Primrec.snd).to_comp.computableIn
    (ComputableIn.const []) hstep) fun ⟨a, l⟩ ↦ ?_
  have hrec : ∀ k ≤ l.length,
      Nat.rec (motive := fun _ ↦ List γ) []
        (fun i acc ↦ acc ++ [f a ((l[i]?).getD default)]) k = (l.take k).map (f a) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      dsimp only
      rw [ih (Nat.le_of_lt hk), List.getElem?_eq_getElem hk, Option.getD_some,
        List.take_succ_eq_append_getElem hk, List.map_append, List.map_singleton]
  simpa using hrec l.length le_rfl

end OracleRecursionCombinators

section PlayHelpers

private def stepFactor (b : Bool) (q : ℚ) : ℚ :=
  if b then 2 * (1 - q) else 2 * q

private lemma stepFactor_nonneg (b : Bool) {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ stepFactor b q := by
  cases b <;> simp only [stepFactor, Bool.false_eq_true, ↓reduceIte] <;> linarith

private lemma mem_klPlay_succ_iff {B : List (ℕ × Bool) →. (ℕ × ℚ)} {X : ℕ → Bool} {k : ℕ}
    {h' : List (ℕ × Bool)} {c' : ℚ} :
    (h', c') ∈ klPlay B X (k + 1) ↔
      ∃ h c n q, (h, c) ∈ klPlay B X k ∧ (n, q) ∈ B h ∧
        h' = h ++ [(n, X n)] ∧ c' = c * stepFactor (X n) q := by
  rw [klPlay_succ, Part.mem_bind_iff]
  simp only [Part.mem_map_iff, Prod.exists, Prod.mk.injEq, stepFactor]
  exact ⟨fun ⟨h, c, hhc, n, q, hnq, hh', hc'⟩ ↦ ⟨h, c, n, q, hhc, hnq, hh'.symm, hc'.symm⟩,
    fun ⟨h, c, n, q, hhc, hnq, hh', hc'⟩ ↦ ⟨h, c, hhc, n, q, hnq, hh'.symm, hc'.symm⟩⟩

end PlayHelpers

section BijectionAndShiftInvariance

private def mapHist (f : ℕ → ℕ) (h : List (ℕ × Bool)) : List (ℕ × Bool) :=
  h.map fun p ↦ (f p.1, p.2)

@[simp] private lemma mapHist_nil (f : ℕ → ℕ) : mapHist f [] = [] := rfl
@[simp] private lemma mapHist_append (f : ℕ → ℕ) (h₁ h₂ : List (ℕ × Bool)) :
    mapHist f (h₁ ++ h₂) = mapHist f h₁ ++ mapHist f h₂ := List.map_append
@[simp] private lemma mapHist_singleton (f : ℕ → ℕ) (n : ℕ) (b : Bool) :
    mapHist f [(n, b)] = [(f n, b)] := rfl
@[simp] private lemma map_fst_mapHist (f : ℕ → ℕ) (h : List (ℕ × Bool)) :
    (mapHist f h).map Prod.fst = (h.map Prod.fst).map f := by simp [mapHist, Function.comp_def]
private lemma mapHist_comp (f g : ℕ → ℕ) (h : List (ℕ × Bool)) :
    mapHist f (mapHist g h) = mapHist (f ∘ g) h := by simp [mapHist, Function.comp_def]
private lemma mapHist_id (h : List (ℕ × Bool)) : mapHist id h = h := by simp [mapHist]

private lemma isScanHistory_mapHist {f : ℕ → ℕ} (hf : Function.Injective f)
    {h : List (ℕ × Bool)} (hh : IsScanHistory h) : IsScanHistory (mapHist f h) := by
  rw [isScanHistory_iff, map_fst_mapHist]
  exact (isScanHistory_iff.mp hh).map hf

private def pullbackStrategy (π : ℕ ≃ ℕ) (B : List (ℕ × Bool) →. (ℕ × ℚ)) :
    List (ℕ × Bool) →. (ℕ × ℚ) :=
  fun h ↦ (B (mapHist π h)).map fun nq ↦ (π.symm nq.1, nq.2)

private lemma isKLBetStrategyIn_pullbackStrategy {O : ℕ → Bool} (π : ℕ ≃ ℕ)
    (hπ : ComputableIn {seqOracle O} π) (hπsymm : ComputableIn {seqOracle O} π.symm)
    {B : List (ℕ × Bool) →. (ℕ × ℚ)} (hB : IsKLBetStrategyIn O B) :
    IsKLBetStrategyIn O (pullbackStrategy π B) := by
  refine isKLBetStrategyIn_iff.mpr ⟨?_, fun h m q hh hm ↦ ?_⟩
  · have hpair : ComputableIn₂ {seqOracle O}
        (fun (_ : Unit) (p : ℕ × Bool) ↦ (π p.1, p.2)) :=
      (hπ.comp (Primrec.fst.comp Primrec.snd).to_comp.computableIn).pair
        (Primrec.snd.comp Primrec.snd).to_comp.computableIn
    have hmap : ComputableIn {seqOracle O} (mapHist π) :=
      (ComputableIn.comp (computableIn_list_map hpair)
        ((ComputableIn.const ()).pair ComputableIn.id)).of_eq fun _ ↦ rfl
    have hpost : ComputableIn₂ {seqOracle O}
        (fun (_ : List (ℕ × Bool)) (nq : ℕ × ℚ) ↦ (π.symm nq.1, nq.2)) :=
      (hπsymm.comp (Primrec.fst.comp Primrec.snd).to_comp.computableIn).pair
        (Primrec.snd.comp Primrec.snd).to_comp.computableIn
    exact recursiveIn_map (recursiveIn_comp_computableIn hB.recursiveIn hmap) hpost
  · simp only [pullbackStrategy, Part.mem_map_iff, Prod.exists, Prod.mk.injEq] at hm
    rcases hm with ⟨n, q', hnq', rfl, rfl⟩
    obtain ⟨hn, hq⟩ := (isKLBetStrategyIn_iff.mp hB).2 (mapHist π h) n q'
      (isScanHistory_mapHist π.injective hh) hnq'
    refine ⟨fun hmem ↦ hn ?_, hq⟩
    rw [map_fst_mapHist, List.mem_map]
    exact ⟨π.symm n, hmem, π.apply_symm_apply n⟩

private lemma mem_klPlay_pullbackStrategy (π : ℕ ≃ ℕ)
    (B : List (ℕ × Bool) →. (ℕ × ℚ)) (X : ℕ → Bool) (k : ℕ)
    {h : List (ℕ × Bool)} {c : ℚ} (hk : (h, c) ∈ klPlay B X k) :
    (mapHist π.symm h, c) ∈ klPlay (pullbackStrategy π B) (X ∘ π) k := by
  induction k generalizing h c with
  | zero =>
    rw [klPlay_zero, Part.mem_some_iff, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    rw [klPlay_zero, Part.mem_some_iff, mapHist_nil]
  | succ k ih =>
    obtain ⟨h₀, c₀, n, q, hk₀, hnq, rfl, rfl⟩ := mem_klPlay_succ_iff.mp hk
    have hinv : mapHist π (mapHist π.symm h₀) = h₀ := by
      rw [mapHist_comp]
      have hcomp : ((π : ℕ → ℕ) ∘ π.symm) = id := funext π.apply_symm_apply
      rw [hcomp, mapHist_id]
    have hB' : (π.symm n, q) ∈ pullbackStrategy π B (mapHist π.symm h₀) := by
      simp only [pullbackStrategy, Part.mem_map_iff, Prod.exists, Prod.mk.injEq, hinv]
      exact ⟨n, q, hnq, rfl, rfl⟩
    rw [mem_klPlay_succ_iff]
    refine ⟨mapHist π.symm h₀, c₀, π.symm n, q, ih hk₀, hB', ?_, ?_⟩ <;> simp

end BijectionAndShiftInvariance

section AbsorptionSimulation

private abbrev SimState := (List (ℕ × Bool) × ℕ) × ℕ
private abbrev TransAuxArg := ((List (ℕ × Bool) × SimState) × (ℕ × Bool)) × (Bool × Bool)

private def absorbedTransAux (q : TransAuxArg) : SimState :=
  if q.2.1 then ((q.1.1.2.1.1 ++ [(q.1.2.1, q.1.2.2)], q.1.1.2.1.2), 0)
  else match q.1.1.1[q.1.1.2.1.2]? with
    | none => ((q.1.1.2.1.1, q.1.1.2.1.2), 1)
    | some kb =>
      if q.2.2 then ((q.1.1.2.1.1 ++ [(q.1.2.1, kb.2)], q.1.1.2.1.2 + 1), 0)
      else ((q.1.1.2.1.1, q.1.1.2.1.2), 2)

private def absorbedTrans (isAbsorbed : ℕ → Bool) (absorbedBit : ℕ → Bool)
    (fwdCoord : ℕ → ℕ) (p : List (ℕ × Bool) × SimState) (n : ℕ) : SimState :=
  absorbedTransAux ((p, (n, absorbedBit n)),
    (isAbsorbed n, decide (((p.1[p.2.1.2]?).getD (0, false)).1 = fwdCoord n)))

private lemma absorbedTrans_eq (isAbsorbed : ℕ → Bool) (absorbedBit : ℕ → Bool)
    (fwdCoord : ℕ → ℕ) (p : List (ℕ × Bool) × SimState) (n : ℕ) :
    absorbedTrans isAbsorbed absorbedBit fwdCoord p n =
      if isAbsorbed n then ((p.2.1.1 ++ [(n, absorbedBit n)], p.2.1.2), 0)
      else match p.1[p.2.1.2]? with
        | none => ((p.2.1.1, p.2.1.2), 1)
        | some kb =>
          if kb.1 = fwdCoord n then ((p.2.1.1 ++ [(n, kb.2)], p.2.1.2 + 1), 0)
          else ((p.2.1.1, p.2.1.2), 2) := by
  dsimp only [absorbedTrans, absorbedTransAux]
  cases isAbsorbed n <;> simp only [Bool.false_eq_true, ↓reduceIte]
  cases p.1[p.2.1.2]? <;> simp

private def absorbedStep (S : List (ℕ × Bool) →. (ℕ × ℚ))
    (isAbsorbed : ℕ → Bool) (absorbedBit : ℕ → Bool) (fwdCoord : ℕ → ℕ)
    (hIn : List (ℕ × Bool)) (st : SimState) : Part SimState :=
  if st.2 ≠ 0 then Part.some st
  else ((S st.1.1).map Prod.fst).map (absorbedTrans isAbsorbed absorbedBit fwdCoord (hIn, st))

private lemma mem_absorbedStep_zero {S : List (ℕ × Bool) →. (ℕ × ℚ)}
    {isAbsorbed : ℕ → Bool} {absorbedBit : ℕ → Bool} {fwdCoord : ℕ → ℕ}
    {hIn : List (ℕ × Bool)} {st st' : SimState} (hst : st.2 = 0) :
    st' ∈ absorbedStep S isAbsorbed absorbedBit fwdCoord hIn st ↔
      ∃ n q, (n, q) ∈ S st.1.1 ∧
        absorbedTrans isAbsorbed absorbedBit fwdCoord (hIn, st) n = st' := by
  simp only [absorbedStep, hst, ne_eq, not_true_eq_false, ↓reduceIte, Part.mem_map_iff,
    Prod.exists]
  constructor
  · rintro ⟨n, ⟨a, q, haq, h1⟩, h2⟩; subst h1 h2; exact ⟨a, q, haq, rfl⟩
  · rintro ⟨n, q, hnq, rfl⟩; exact ⟨n, ⟨n, q, hnq, rfl⟩, rfl⟩

private def absorbedTrace (S : List (ℕ × Bool) →. (ℕ × ℚ))
    (isAbsorbed : ℕ → Bool) (absorbedBit : ℕ → Bool) (fwdCoord : ℕ → ℕ)
    (hIn : List (ℕ × Bool)) (t : ℕ) : Part SimState :=
  Nat.rec (Part.some (([], 0), 0))
    (fun _ ih ↦ ih.bind (absorbedStep S isAbsorbed absorbedBit fwdCoord hIn)) t

private def absorbedHalt (S : List (ℕ × Bool) →. (ℕ × ℚ))
    (isAbsorbed : ℕ → Bool) (absorbedBit : ℕ → Bool) (fwdCoord : ℕ → ℕ)
    (hIn : List (ℕ × Bool)) : Part ℕ :=
  Nat.rfind fun t ↦ (absorbedTrace S isAbsorbed absorbedBit fwdCoord hIn t).map
    fun st ↦ decide (st.2 ≠ 0)

private def absorbedStrategy (S : List (ℕ × Bool) →. (ℕ × ℚ))
    (isAbsorbed : ℕ → Bool) (absorbedBit : ℕ → Bool) (fwdCoord : ℕ → ℕ) :
    List (ℕ × Bool) →. (ℕ × ℚ) :=
  fun hIn ↦ (absorbedHalt S isAbsorbed absorbedBit fwdCoord hIn).bind fun t ↦
    (absorbedTrace S isAbsorbed absorbedBit fwdCoord hIn t).bind fun st ↦
      if st.2 = 1 then (S st.1.1).map fun nq ↦ (fwdCoord nq.1, nq.2) else Part.none

private lemma computable_simTagNeZero : Computable (fun st : SimState ↦ decide (st.2 ≠ 0)) :=
  (Primrec.not.comp ((PrimrecRel.decide Primrec.eq).comp
    Primrec.snd (Primrec.const 0))).to_comp

private lemma computable_simTagEqOne : Computable (fun st : SimState ↦ decide (st.2 = 1)) :=
  ((PrimrecRel.decide Primrec.eq).comp Primrec.snd (Primrec.const 1)).to_comp

private lemma primrec_absorbedTransAux : Primrec absorbedTransAux := by
  have hpH : Primrec (fun q : TransAuxArg ↦ q.1.1.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hpI : Primrec (fun q : TransAuxArg ↦ q.1.1.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
  have hpIn : Primrec (fun q : TransAuxArg ↦ q.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hpN : Primrec (fun q : TransAuxArg ↦ q.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hpB : Primrec (fun q : TransAuxArg ↦ q.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hget : Primrec (fun q : TransAuxArg ↦ (q.1.1.1[q.1.1.2.1.2]?).getD (0, false)) :=
    Primrec.option_getD_default.comp (Primrec.list_getElem?.comp hpIn hpI)
  have hisSome : Primrec (fun q : TransAuxArg ↦ (q.1.1.1[q.1.1.2.1.2]?).isSome) :=
    Primrec.option_isSome.comp (Primrec.list_getElem?.comp hpIn hpI)
  have hb1 : Primrec (fun q : TransAuxArg ↦
      ((q.1.1.2.1.1 ++ [(q.1.2.1, q.1.2.2)], q.1.1.2.1.2), 0)) :=
    ((Primrec.list_concat.comp hpH (hpN.pair hpB)).pair hpI).pair (Primrec.const 0)
  have hmatch : Primrec (fun q : TransAuxArg ↦
      ((q.1.1.2.1.1 ++ [(q.1.2.1, ((q.1.1.1[q.1.1.2.1.2]?).getD (0, false)).2)],
        q.1.1.2.1.2 + 1), 0)) :=
    ((Primrec.list_concat.comp hpH (hpN.pair (Primrec.snd.comp hget))).pair
      (Primrec.succ.comp hpI)).pair (Primrec.const 0)
  have hnone : Primrec (fun q : TransAuxArg ↦ ((q.1.1.2.1.1, q.1.1.2.1.2), 1)) :=
    (hpH.pair hpI).pair (Primrec.const 1)
  have habort : Primrec (fun q : TransAuxArg ↦ ((q.1.1.2.1.1, q.1.1.2.1.2), 2)) :=
    (hpH.pair hpI).pair (Primrec.const 2)
  have hsome := Primrec.cond (Primrec.snd.comp Primrec.snd) hmatch habort
  have hinner := Primrec.cond hisSome hsome hnone
  refine (Primrec.cond (Primrec.fst.comp Primrec.snd) hb1 hinner).of_eq fun q ↦ ?_
  rcases q with ⟨⟨p, nb⟩, ⟨b₁, b₂⟩⟩
  dsimp only [absorbedTransAux]
  cases b₁
  · cases p.1[p.2.1.2]? with
    | none => simp
    | some kb => cases b₂ <;> simp
  · simp

private lemma computableIn_absorbedTrans {O : ℕ → Bool}
    {isAbsorbed : ℕ → Bool} (hisAbs : Computable isAbsorbed)
    {absorbedBit : ℕ → Bool} (habsBit : ComputableIn {seqOracle O} absorbedBit)
    {fwdCoord : ℕ → ℕ} (hfwd : Computable fwdCoord) :
    ComputableIn₂ {seqOracle O} (absorbedTrans isAbsorbed absorbedBit fwdCoord) := by
  have hp : Computable (fun q : (List (ℕ × Bool) × SimState) × ℕ ↦ q.1) := Computable.fst
  have hn : Computable (fun q : (List (ℕ × Bool) × SimState) × ℕ ↦ q.2) := Computable.snd
  have hpIn : Computable (fun q : (List (ℕ × Bool) × SimState) × ℕ ↦ q.1.1) :=
    (Computable.comp Primrec.fst.to_comp hp).of_eq fun _ ↦ rfl
  have hpI : Computable (fun q : (List (ℕ × Bool) × SimState) × ℕ ↦ q.1.2.1.2) :=
    (Computable.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)).to_comp hp).of_eq
      fun _ ↦ rfl
  have hgetFst : Computable (fun q : (List (ℕ × Bool) × SimState) × ℕ ↦
      ((q.1.1[q.1.2.1.2]?).getD (0, false)).1) :=
    (Computable.comp (Primrec.fst.comp (Primrec.option_getD_default.comp
      (Primrec.list_getElem?.comp Primrec.fst Primrec.snd))).to_comp (hpIn.pair hpI)).of_eq
      fun _ ↦ rfl
  have hfwdn : Computable (fun q : (List (ℕ × Bool) × SimState) × ℕ ↦ fwdCoord q.2) :=
    (Computable.comp hfwd hn).of_eq fun _ ↦ rfl
  have heq : Computable (fun q : (List (ℕ × Bool) × SimState) × ℕ ↦
      decide (((q.1.1[q.1.2.1.2]?).getD (0, false)).1 = fwdCoord q.2)) :=
    (Computable.comp (PrimrecRel.decide Primrec.eq).to_comp (hgetFst.pair hfwdn)).of_eq fun _ ↦ rfl
  have hisAbsn : Computable (fun q : (List (ℕ × Bool) × SimState) × ℕ ↦ isAbsorbed q.2) :=
    (Computable.comp hisAbs hn).of_eq fun _ ↦ rfl
  have hflags : Computable (fun q : (List (ℕ × Bool) × SimState) × ℕ ↦
      (isAbsorbed q.2, decide (((q.1.1[q.1.2.1.2]?).getD (0, false)).1 = fwdCoord q.2))) :=
    hisAbsn.pair heq
  have habsn : ComputableIn {seqOracle O}
      (fun q : (List (ℕ × Bool) × SimState) × ℕ ↦ absorbedBit q.2) :=
    (ComputableIn.comp habsBit hn.computableIn).of_eq fun _ ↦ rfl
  have hnb : ComputableIn {seqOracle O}
      (fun q : (List (ℕ × Bool) × SimState) × ℕ ↦ (q.2, absorbedBit q.2)) :=
    hn.computableIn.pair habsn
  have harg : ComputableIn {seqOracle O}
      (fun q : (List (ℕ × Bool) × SimState) × ℕ ↦
        ((q.1, (q.2, absorbedBit q.2)),
          (isAbsorbed q.2, decide (((q.1.1[q.1.2.1.2]?).getD (0, false)).1 = fwdCoord q.2)))) :=
    (hp.computableIn.pair hnb).pair hflags.computableIn
  exact (ComputableIn.comp primrec_absorbedTransAux.to_comp.computableIn harg).of_eq fun _ ↦ rfl

private lemma recursiveIn_absorbedStep {O : ℕ → Bool}
    {S : List (ℕ × Bool) →. (ℕ × ℚ)} (hS : RecursiveIn {seqOracle O} S)
    {isAbsorbed : ℕ → Bool} (hisAbs : Computable isAbsorbed)
    {absorbedBit : ℕ → Bool} (habsBit : ComputableIn {seqOracle O} absorbedBit)
    {fwdCoord : ℕ → ℕ} (hfwd : Computable fwdCoord) :
    RecursiveIn₂ {seqOracle O} (absorbedStep S isAbsorbed absorbedBit fwdCoord) := by
  have hSfst : RecursiveIn {seqOracle O} (fun h : List (ℕ × Bool) ↦ (S h).map Prod.fst) :=
    recursiveIn_map hS (Primrec.fst.comp Primrec.snd).to_comp.computableIn
  have hSmap : RecursiveIn {seqOracle O} (fun p : List (ℕ × Bool) × SimState ↦
      ((S p.2.1.1).map Prod.fst).map (absorbedTrans isAbsorbed absorbedBit fwdCoord p)) :=
    recursiveIn_map
      (recursiveIn_comp_computableIn (f := fun h : List (ℕ × Bool) ↦ (S h).map Prod.fst) hSfst
        (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)).to_comp.computableIn)
      (computableIn_absorbedTrans hisAbs habsBit hfwd)
  have hguard : Computable (fun p : List (ℕ × Bool) × SimState ↦ decide (p.2.2 ≠ 0)) :=
    computable_simTagNeZero.comp Primrec.snd.to_comp
  refine RecursiveIn.of_eq (recursiveIn_cond hguard.computableIn
    Primrec.snd.to_comp.computableIn.recursiveIn hSmap) fun ⟨hIn, st⟩ ↦ ?_
  by_cases htag : st.2 = 0 <;> simp [absorbedStep, htag]

private lemma recursiveIn_absorbedTrace {O : ℕ → Bool}
    {S : List (ℕ × Bool) →. (ℕ × ℚ)} (hS : RecursiveIn {seqOracle O} S)
    {isAbsorbed : ℕ → Bool} (hisAbs : Computable isAbsorbed)
    {absorbedBit : ℕ → Bool} (habsBit : ComputableIn {seqOracle O} absorbedBit)
    {fwdCoord : ℕ → ℕ} (hfwd : Computable fwdCoord) :
    RecursiveIn₂ {seqOracle O} (absorbedTrace S isAbsorbed absorbedBit fwdCoord) :=
  recursiveIn_prec (ComputableIn.const (([], 0), 0)).recursiveIn
    (recursiveIn_absorbedStep hS hisAbs habsBit hfwd)

private lemma recursiveIn_absorbedHalt {O : ℕ → Bool}
    {S : List (ℕ × Bool) →. (ℕ × ℚ)} (hS : RecursiveIn {seqOracle O} S)
    {isAbsorbed : ℕ → Bool} (hisAbs : Computable isAbsorbed)
    {absorbedBit : ℕ → Bool} (habsBit : ComputableIn {seqOracle O} absorbedBit)
    {fwdCoord : ℕ → ℕ} (hfwd : Computable fwdCoord) :
    RecursiveIn {seqOracle O} (absorbedHalt S isAbsorbed absorbedBit fwdCoord) := by
  have htrace := recursiveIn_absorbedTrace hS hisAbs habsBit hfwd
  have hpred : RecursiveIn₂ {seqOracle O}
      (fun (hIn : List (ℕ × Bool)) (t : ℕ) ↦
        (absorbedTrace S isAbsorbed absorbedBit fwdCoord hIn t).map
          fun st ↦ decide (st.2 ≠ 0)) :=
    recursiveIn_map htrace (computable_simTagNeZero.computableIn.comp ComputableIn.snd)
  exact recursiveIn_rfind hpred

private lemma recursiveIn_absorbedStrategy {O : ℕ → Bool}
    {S : List (ℕ × Bool) →. (ℕ × ℚ)} (hS : RecursiveIn {seqOracle O} S)
    {isAbsorbed : ℕ → Bool} (hisAbs : Computable isAbsorbed)
    {absorbedBit : ℕ → Bool} (habsBit : ComputableIn {seqOracle O} absorbedBit)
    {fwdCoord : ℕ → ℕ} (hfwd : Computable fwdCoord) :
    RecursiveIn {seqOracle O} (absorbedStrategy S isAbsorbed absorbedBit fwdCoord) := by
  have hSmap : RecursiveIn {seqOracle O}
      (fun st : SimState ↦ (S st.1.1).map fun nq ↦ (fwdCoord nq.1, nq.2)) :=
    recursiveIn_map
      (recursiveIn_comp_computableIn hS (Primrec.fst.comp Primrec.fst).to_comp.computableIn)
      ((hfwd.comp (Primrec.fst.comp Primrec.snd).to_comp).pair
        (Primrec.snd.comp Primrec.snd).to_comp).computableIn
  have hfin : RecursiveIn {seqOracle O}
      (fun st : SimState ↦
        if st.2 = 1 then (S st.1.1).map fun nq ↦ (fwdCoord nq.1, nq.2) else Part.none) :=
    (recursiveIn_cond computable_simTagEqOne.computableIn hSmap RecursiveIn.none).of_eq
      fun st ↦ by simp
  exact recursiveIn_bind (recursiveIn_absorbedHalt hS hisAbs habsBit hfwd)
    (recursiveIn_bind (recursiveIn_absorbedTrace hS hisAbs habsBit hfwd)
      (recursiveIn_comp_computableIn hfin ComputableIn.snd))

private lemma absorbedTrace_step_inv {O : ℕ → Bool}
    {S : List (ℕ × Bool) →. (ℕ × ℚ)} (hS : IsKLBetStrategyIn O S)
    {isAbsorbed : ℕ → Bool} {absorbedBit : ℕ → Bool} {fwdCoord bwdCoord : ℕ → ℕ}
    (hbwdFwd : ∀ n, isAbsorbed n = false → bwdCoord (fwdCoord n) = n)
    (habsBwd : ∀ k, isAbsorbed (bwdCoord k) = false)
    (hfwdBwd : ∀ k, fwdCoord (bwdCoord k) = k)
    (hIn : List (ℕ × Bool)) {s : ℕ}
    (htMin : ∀ {j : ℕ}, j < s + 1 →
      false ∈ (absorbedTrace S isAbsorbed absorbedBit fwdCoord hIn j).map
        fun st ↦ decide (st.2 ≠ 0)) :
    ∀ j ≤ s, ∃ stj ∈ absorbedTrace S isAbsorbed absorbedBit fwdCoord hIn j,
      stj.2 = 0 ∧ IsScanHistory stj.1.1 ∧ stj.1.2 ≤ hIn.length ∧
        ∀ m : ℕ, bwdCoord m ∈ stj.1.1.map Prod.fst ↔ m ∈ (hIn.take stj.1.2).map Prod.fst := by
  intro j hj
  induction j with
  | zero =>
    refine ⟨(([], 0), 0), by simp [absorbedTrace], rfl, isScanHistory_nil,
      Nat.zero_le _, fun m ↦ by simp⟩
  | succ j ih =>
    obtain ⟨stj, hstj, htagj, hhj, hij, hmapj⟩ := ih (Nat.le_of_lt hj)
    have hfalseMem := htMin (Nat.lt_succ_of_le hj)
    rw [Part.mem_map_iff] at hfalseMem
    rcases hfalseMem with ⟨st', hst', hfalse⟩
    simp only [decide_eq_false_iff_not, ne_eq, not_not] at hfalse
    rcases Part.mem_bind_iff.mp hst' with ⟨stj', hstj', hstep⟩
    obtain rfl : stj = stj' := Part.mem_unique hstj hstj'
    obtain ⟨n, q', hnq', hst'Eq⟩ := (mem_absorbedStep_zero htagj).mp hstep
    rw [absorbedTrans_eq] at hst'Eq
    have hnNotMem : n ∉ stj.1.1.map Prod.fst :=
      ((isKLBetStrategyIn_iff.mp hS).2 stj.1.1 n q' hhj hnq').1
    by_cases habs : isAbsorbed n = true
    · simp only [habs, ↓reduceIte] at hst'Eq; subst hst'Eq
      refine ⟨_, hst', rfl, isScanHistory_concat hhj hnNotMem, hij, fun m ↦ ?_⟩
      have hne : bwdCoord m ≠ n := fun hEq ↦ by
        have h1 := habsBwd m; rw [hEq, habs] at h1; exact Bool.noConfusion h1
      simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton, hne,
        or_false, hmapj m]
    · have habsF : isAbsorbed n = false := Bool.eq_false_iff.mpr habs
      simp only [habs, Bool.false_eq_true, ↓reduceIte] at hst'Eq
      cases hopt : hIn[stj.1.2]? with
      | none => rw [hopt] at hst'Eq; subst hst'Eq; simp at hfalse
      | some kb =>
        rw [hopt] at hst'Eq
        by_cases hkb : kb.1 = fwdCoord n
        · simp only [hkb, ↓reduceIte] at hst'Eq; subst hst'Eq
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hopt
          refine ⟨_, hst', rfl, isScanHistory_concat hhj hnNotMem, hlt, fun m ↦ ?_⟩
          have hiff : bwdCoord m = n ↔ m = hIn[stj.1.2].1 :=
            ⟨fun hEq ↦ by rw [← hfwdBwd m, hEq, hkb],
             fun hEq ↦ by rw [hEq, hkb, hbwdFwd n habsF]⟩
          rw [List.take_succ_eq_append_getElem hlt]
          simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton,
            hiff, hmapj m]
        · simp only [hkb, ↓reduceIte] at hst'Eq; subst hst'Eq; simp at hfalse

private lemma isKLBetStrategyIn_absorbedStrategy {O : ℕ → Bool}
    {S : List (ℕ × Bool) →. (ℕ × ℚ)} (hS : IsKLBetStrategyIn O S)
    {isAbsorbed : ℕ → Bool} (hisAbs : Computable isAbsorbed)
    {absorbedBit : ℕ → Bool} (habsBit : ComputableIn {seqOracle O} absorbedBit)
    {fwdCoord bwdCoord : ℕ → ℕ} (hfwd : Computable fwdCoord)
    (hbwdFwd : ∀ n, isAbsorbed n = false → bwdCoord (fwdCoord n) = n)
    (habsBwd : ∀ k, isAbsorbed (bwdCoord k) = false)
    (hfwdBwd : ∀ k, fwdCoord (bwdCoord k) = k) :
    IsKLBetStrategyIn O (absorbedStrategy S isAbsorbed absorbedBit fwdCoord) := by
  refine isKLBetStrategyIn_iff.mpr
    ⟨recursiveIn_absorbedStrategy hS.recursiveIn hisAbs habsBit hfwd, fun hIn k q _ hmem ↦ ?_⟩
  simp only [absorbedStrategy, Part.mem_bind_iff] at hmem
  rcases hmem with ⟨t, htHalt, st, htTrace, hst⟩
  by_cases htag : st.2 = 1
  · simp only [htag, ↓reduceIte, Part.mem_map_iff] at hst
    rcases hst with ⟨⟨n', q'⟩, hnq', hEq⟩
    obtain ⟨hkEq, rfl⟩ := Prod.mk.inj hEq
    obtain ⟨_, htMin⟩ := Nat.mem_rfind.mp htHalt
    cases t with
    | zero =>
      have ht0 : st ∈ (Part.some (([], 0), 0) : Part SimState) := htTrace
      rw [Part.mem_some_iff] at ht0; subst ht0; simp at htag
    | succ s =>
      obtain ⟨sts, hsts, htags, hhs, his, hmaps⟩ :=
        absorbedTrace_step_inv hS hbwdFwd habsBwd hfwdBwd hIn htMin s le_rfl
      rcases Part.mem_bind_iff.mp htTrace with ⟨sts', hsts', hstep⟩
      obtain rfl : sts = sts' := Part.mem_unique hsts hsts'
      obtain ⟨n, q'', hnq'', hstEq⟩ := (mem_absorbedStep_zero htags).mp hstep
      rw [absorbedTrans_eq] at hstEq
      by_cases habs : isAbsorbed n = true
      · simp only [habs, ↓reduceIte] at hstEq; subst hstEq; simp at htag
      · have habsF : isAbsorbed n = false := Bool.eq_false_iff.mpr habs
        simp only [habs, Bool.false_eq_true, ↓reduceIte] at hstEq
        cases hopt : hIn[sts.1.2]? with
        | none =>
          rw [hopt] at hstEq; subst hstEq
          obtain rfl : n = n' := congr_arg Prod.fst (Part.mem_unique hnq'' hnq')
          have hlenEq : sts.1.2 = hIn.length := le_antisymm his (List.getElem?_eq_none_iff.mp hopt)
          obtain ⟨hnNotMem, hq⟩ := (isKLBetStrategyIn_iff.mp hS).2 sts.1.1 n q' hhs hnq'
          refine ⟨fun hmem ↦ hnNotMem ?_, hq⟩
          rw [← hbwdFwd n habsF]
          exact (hmaps (fwdCoord n)).mpr (by rw [hkEq]; simpa [hlenEq] using hmem)
        | some kb =>
          rw [hopt] at hstEq; dsimp only at hstEq
          split_ifs at hstEq <;> (subst hstEq; simp at htag)
  · simp only [htag, ↓reduceIte] at hst; simp at hst

private def playState (S : List (ℕ × Bool) →. (ℕ × ℚ)) (X : ℕ → Bool)
    (hdom : ∀ t : ℕ, (klPlay S X t).Dom) (t : ℕ) : List (ℕ × Bool) × ℚ :=
  (klPlay S X t).get (hdom t)

private lemma playState_mem (S : List (ℕ × Bool) →. (ℕ × ℚ)) (X : ℕ → Bool)
    (hdom : ∀ t : ℕ, (klPlay S X t).Dom) (t : ℕ) :
    playState S X hdom t ∈ klPlay S X t := Part.get_mem (hdom t)

private lemma playState_zero (S : List (ℕ × Bool) →. (ℕ × ℚ)) (X : ℕ → Bool)
    (hdom : ∀ t : ℕ, (klPlay S X t).Dom) :
    playState S X hdom 0 = ([], 1) := Part.mem_unique (playState_mem S X hdom 0) (by simp)

private lemma playState_succ_spec (S : List (ℕ × Bool) →. (ℕ × ℚ)) (X : ℕ → Bool)
    (hdom : ∀ t : ℕ, (klPlay S X t).Dom) (t : ℕ) :
    ∃ n q, (n, q) ∈ S (playState S X hdom t).1 ∧
      (playState S X hdom (t + 1)).1 = (playState S X hdom t).1 ++ [(n, X n)] ∧
      (playState S X hdom (t + 1)).2 = (playState S X hdom t).2 * stepFactor (X n) q := by
  obtain ⟨h, c, n, q, ht, hnq, hh', hc'⟩ := mem_klPlay_succ_iff.mp (playState_mem S X hdom (t + 1))
  have hEq := Part.mem_unique ht (playState_mem S X hdom t)
  rw [← Prod.mk.eta (p := playState S X hdom t)] at hEq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  exact ⟨n, q, hnq, hh', hc'⟩

private lemma dom_strategy_playState (S : List (ℕ × Bool) →. (ℕ × ℚ)) (X : ℕ → Bool)
    (hdom : ∀ t : ℕ, (klPlay S X t).Dom) (t : ℕ) :
    (S (playState S X hdom t).1).Dom := by
  obtain ⟨n, q, hnq, _, _⟩ := playState_succ_spec S X hdom t
  exact Part.dom_iff_mem.mpr ⟨(n, q), hnq⟩

private def playMove (S : List (ℕ × Bool) →. (ℕ × ℚ)) (X : ℕ → Bool)
    (hdom : ∀ t : ℕ, (klPlay S X t).Dom) (t : ℕ) : ℕ × ℚ :=
  (S (playState S X hdom t).1).get (dom_strategy_playState S X hdom t)

private lemma playMove_mem (S : List (ℕ × Bool) →. (ℕ × ℚ)) (X : ℕ → Bool)
    (hdom : ∀ t : ℕ, (klPlay S X t).Dom) (t : ℕ) :
    playMove S X hdom t ∈ S (playState S X hdom t).1 :=
  Part.get_mem (dom_strategy_playState S X hdom t)

private lemma playState_succ_fst (S : List (ℕ × Bool) →. (ℕ × ℚ)) (X : ℕ → Bool)
    (hdom : ∀ t : ℕ, (klPlay S X t).Dom) (t : ℕ) :
    (playState S X hdom (t + 1)).1 =
      (playState S X hdom t).1 ++ [((playMove S X hdom t).1, X (playMove S X hdom t).1)] := by
  obtain ⟨n, q, hnq, hh', _⟩ := playState_succ_spec S X hdom t
  have hEq := Part.mem_unique hnq (playMove_mem S X hdom t)
  rw [← Prod.mk.eta (p := playMove S X hdom t)] at hEq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  exact hh'

private lemma playState_succ_snd (S : List (ℕ × Bool) →. (ℕ × ℚ)) (X : ℕ → Bool)
    (hdom : ∀ t : ℕ, (klPlay S X t).Dom) (t : ℕ) :
    (playState S X hdom (t + 1)).2 = (playState S X hdom t).2 *
      stepFactor (X (playMove S X hdom t).1) (playMove S X hdom t).2 := by
  obtain ⟨n, q, hnq, _, hc'⟩ := playState_succ_spec S X hdom t
  have hEq := Part.mem_unique hnq (playMove_mem S X hdom t)
  rw [← Prod.mk.eta (p := playMove S X hdom t)] at hEq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
  exact hc'

private def fwdHist (S : List (ℕ × Bool) →. (ℕ × ℚ)) (XFull XFwd : ℕ → Bool)
    (hdom : ∀ t : ℕ, (klPlay S XFull t).Dom) (isAbsorbed : ℕ → Bool) (fwdCoord : ℕ → ℕ) :
    ℕ → List (ℕ × Bool)
  | 0 => []
  | t + 1 =>
    let mv := playMove S XFull hdom t
    if isAbsorbed mv.1 then fwdHist S XFull XFwd hdom isAbsorbed fwdCoord t
    else fwdHist S XFull XFwd hdom isAbsorbed fwdCoord t ++
      [(fwdCoord mv.1, XFwd (fwdCoord mv.1))]

private def fwdCap (S : List (ℕ × Bool) →. (ℕ × ℚ)) (XFull XFwd : ℕ → Bool)
    (hdom : ∀ t : ℕ, (klPlay S XFull t).Dom) (isAbsorbed : ℕ → Bool) (fwdCoord : ℕ → ℕ) :
    ℕ → ℚ
  | 0 => 1
  | t + 1 =>
    let mv := playMove S XFull hdom t
    if isAbsorbed mv.1 then fwdCap S XFull XFwd hdom isAbsorbed fwdCoord t
    else fwdCap S XFull XFwd hdom isAbsorbed fwdCoord t *
      stepFactor (XFwd (fwdCoord mv.1)) mv.2

private def absCap (S : List (ℕ × Bool) →. (ℕ × ℚ)) (XFull : ℕ → Bool)
    (hdom : ∀ t : ℕ, (klPlay S XFull t).Dom) (isAbsorbed : ℕ → Bool) :
    ℕ → ℚ
  | 0 => 1
  | t + 1 =>
    let mv := playMove S XFull hdom t
    if isAbsorbed mv.1 then absCap S XFull hdom isAbsorbed t * stepFactor (XFull mv.1) mv.2
    else absCap S XFull hdom isAbsorbed t

private lemma playCap_eq_fwdCap_mul_absCap (S : List (ℕ × Bool) →. (ℕ × ℚ)) (XFull XFwd : ℕ → Bool)
    (hdom : ∀ t : ℕ, (klPlay S XFull t).Dom) (isAbsorbed : ℕ → Bool) (fwdCoord bwdCoord : ℕ → ℕ)
    (hbwdFwd : ∀ n, isAbsorbed n = false → bwdCoord (fwdCoord n) = n)
    (hFwdBit : ∀ k, XFwd k = XFull (bwdCoord k)) (t : ℕ) :
    (playState S XFull hdom t).2 =
      fwdCap S XFull XFwd hdom isAbsorbed fwdCoord t * absCap S XFull hdom isAbsorbed t := by
  induction t with
  | zero => simp [playState_zero, fwdCap, absCap]
  | succ t ih =>
    rw [playState_succ_snd, ih]; dsimp only [fwdCap, absCap]
    by_cases habs : isAbsorbed (playMove S XFull hdom t).1 = true
    · simp only [habs, ↓reduceIte]; ring
    · have habsF : isAbsorbed (playMove S XFull hdom t).1 = false := Bool.eq_false_iff.mpr habs
      have hbit : XFwd (fwdCoord (playMove S XFull hdom t).1) =
          XFull (playMove S XFull hdom t).1 := by rw [hFwdBit, hbwdFwd _ habsF]
      simp only [habs, Bool.false_eq_true, ↓reduceIte, hbit]; ring

private lemma absCap_nonneg {O : ℕ → Bool} {S : List (ℕ × Bool) →. (ℕ × ℚ)}
    (hS : IsKLBetStrategyIn O S) (XFull : ℕ → Bool)
    (hdom : ∀ t : ℕ, (klPlay S XFull t).Dom) (isAbsorbed : ℕ → Bool) (t : ℕ) :
    0 ≤ absCap S XFull hdom isAbsorbed t := by
  induction t with
  | zero => simp [absCap]
  | succ t ih =>
    dsimp only [absCap]; split_ifs
    · have hh := isScanHistory_of_mem_klPlay hS (playState_mem S XFull hdom t)
      have hq := (isKLBetStrategyIn_iff.mp hS).2 _ _ _ hh (playMove_mem S XFull hdom t)
      exact mul_nonneg ih (stepFactor_nonneg _ hq.2.1 hq.2.2)
    · exact ih

private lemma fwdHist_prefix_of_le (S : List (ℕ × Bool) →. (ℕ × ℚ)) (XFull XFwd : ℕ → Bool)
    (hdom : ∀ t : ℕ, (klPlay S XFull t).Dom) (isAbsorbed : ℕ → Bool) (fwdCoord : ℕ → ℕ)
    {a b : ℕ} (hab : a ≤ b) :
    fwdHist S XFull XFwd hdom isAbsorbed fwdCoord a <+:
      fwdHist S XFull XFwd hdom isAbsorbed fwdCoord b := by
  induction hab with
  | refl => exact List.prefix_refl _
  | @step k _ ih =>
    refine ih.trans ?_; dsimp only [fwdHist]; split_ifs
    · exact List.prefix_refl _
    · exact List.prefix_append _ _

private lemma absorbedTrace_fwdHist (S : List (ℕ × Bool) →. (ℕ × ℚ)) (XFull XFwd : ℕ → Bool)
    (hdom : ∀ t : ℕ, (klPlay S XFull t).Dom)
    (isAbsorbed : ℕ → Bool) (absorbedBit : ℕ → Bool) (fwdCoord bwdCoord : ℕ → ℕ)
    (hAbsBit : ∀ n, isAbsorbed n = true → absorbedBit n = XFull n)
    (hFwdBit : ∀ k, XFwd k = XFull (bwdCoord k))
    (hbwdFwd : ∀ n, isAbsorbed n = false → bwdCoord (fwdCoord n) = n)
    (t j : ℕ) (hj : j ≤ t) :
    (((playState S XFull hdom j).1,
        (fwdHist S XFull XFwd hdom isAbsorbed fwdCoord j).length), 0) ∈
      absorbedTrace S isAbsorbed absorbedBit fwdCoord
        (fwdHist S XFull XFwd hdom isAbsorbed fwdCoord t) j := by
  induction j with
  | zero => simp [absorbedTrace, playState_zero, fwdHist]
  | succ j ih =>
    have ih' := ih (Nat.le_of_lt hj)
    dsimp only [absorbedTrace]; rw [Part.mem_bind_iff]
    refine ⟨_, ih', (mem_absorbedStep_zero rfl).mpr
      ⟨(playMove S XFull hdom j).1, (playMove S XFull hdom j).2, playMove_mem S XFull hdom j, ?_⟩⟩
    rw [absorbedTrans_eq]
    by_cases habs : isAbsorbed (playMove S XFull hdom j).1 = true
    · simp only [habs, ↓reduceIte, fwdHist, playState_succ_fst, hAbsBit _ habs]
    · have habsF : isAbsorbed (playMove S XFull hdom j).1 = false := Bool.eq_false_iff.mpr habs
      simp only [habs, Bool.false_eq_true, ↓reduceIte]
      have hsuccEq : fwdHist S XFull XFwd hdom isAbsorbed fwdCoord (j + 1) =
          fwdHist S XFull XFwd hdom isAbsorbed fwdCoord j ++
            [(fwdCoord (playMove S XFull hdom j).1,
              XFwd (fwdCoord (playMove S XFull hdom j).1))] := by simp [fwdHist, habs]
      obtain ⟨rest, hrest⟩ := fwdHist_prefix_of_le S XFull XFwd hdom isAbsorbed fwdCoord hj
      rw [hsuccEq, List.append_assoc] at hrest
      have hget : (fwdHist S XFull XFwd hdom isAbsorbed fwdCoord t)[
          (fwdHist S XFull XFwd hdom isAbsorbed fwdCoord j).length]? =
          some (fwdCoord (playMove S XFull hdom j).1,
            XFwd (fwdCoord (playMove S XFull hdom j).1)) := by
        rw [← hrest, List.getElem?_append_right le_rfl]; simp
      rw [hget]
      simp only [↓reduceIte, fwdHist, habs, Bool.false_eq_true, List.length_append,
        List.length_singleton, playState_succ_fst, hFwdBit, hbwdFwd _ habsF]

private lemma mem_klPlay_absorbedStrategy (S : List (ℕ × Bool) →. (ℕ × ℚ)) (XFull XFwd : ℕ → Bool)
    (hdom : ∀ t : ℕ, (klPlay S XFull t).Dom)
    (isAbsorbed : ℕ → Bool) (absorbedBit : ℕ → Bool) (fwdCoord bwdCoord : ℕ → ℕ)
    (hAbsBit : ∀ n, isAbsorbed n = true → absorbedBit n = XFull n)
    (hFwdBit : ∀ k, XFwd k = XFull (bwdCoord k))
    (hbwdFwd : ∀ n, isAbsorbed n = false → bwdCoord (fwdCoord n) = n) (t : ℕ) :
    (fwdHist S XFull XFwd hdom isAbsorbed fwdCoord t,
      fwdCap S XFull XFwd hdom isAbsorbed fwdCoord t) ∈
      klPlay (absorbedStrategy S isAbsorbed absorbedBit fwdCoord) XFwd
        (fwdHist S XFull XFwd hdom isAbsorbed fwdCoord t).length := by
  induction t with
  | zero => simp [fwdHist, fwdCap]
  | succ t ih =>
    by_cases habs : isAbsorbed (playMove S XFull hdom t).1 = true
    · simp only [fwdHist, fwdCap, habs, ↓reduceIte]; exact ih
    · let k := fwdCoord (playMove S XFull hdom t).1
      let q := (playMove S XFull hdom t).2
      let hIn := fwdHist S XFull XFwd hdom isAbsorbed fwdCoord t
      have hStrat : (k, q) ∈ absorbedStrategy S isAbsorbed absorbedBit fwdCoord hIn := by
        have htTrace := absorbedTrace_fwdHist S XFull XFwd hdom isAbsorbed absorbedBit
          fwdCoord bwdCoord hAbsBit hFwdBit hbwdFwd t t le_rfl
        have ht1Trace : (((playState S XFull hdom t).1, hIn.length), 1) ∈
            absorbedTrace S isAbsorbed absorbedBit fwdCoord hIn (t + 1) := by
          dsimp only [absorbedTrace]; rw [Part.mem_bind_iff]
          refine ⟨_, htTrace, (mem_absorbedStep_zero rfl).mpr
            ⟨(playMove S XFull hdom t).1, (playMove S XFull hdom t).2, playMove_mem S XFull hdom t,
              ?_⟩⟩
          have hnone : hIn[hIn.length]? = none := List.getElem?_eq_none le_rfl
          rw [absorbedTrans_eq]; simp only [habs, Bool.false_eq_true, ↓reduceIte]; rw [hnone]
        have htHalt : t + 1 ∈ absorbedHalt S isAbsorbed absorbedBit fwdCoord hIn := by
          have hr := @Nat.mem_rfind
            (fun s ↦ Part.map (fun st ↦ decide (st.2 ≠ 0))
              (absorbedTrace S isAbsorbed absorbedBit fwdCoord hIn s)) (t + 1)
          change t + 1 ∈ Nat.rfind (fun s ↦ Part.map (fun st ↦ decide (st.2 ≠ 0))
            (absorbedTrace S isAbsorbed absorbedBit fwdCoord hIn s))
          rw [hr]
          refine ⟨?_, fun {j} hj ↦ ?_⟩
          · rw [Part.mem_map_iff]; exact ⟨_, ht1Trace, by simp⟩
          · have hjTrace := absorbedTrace_fwdHist S XFull XFwd hdom isAbsorbed absorbedBit fwdCoord
              bwdCoord hAbsBit hFwdBit hbwdFwd t j (Nat.lt_succ_iff.mp hj)
            rw [Part.mem_map_iff]; exact ⟨_, hjTrace, by simp⟩
        simp only [absorbedStrategy, Part.mem_bind_iff]
        refine ⟨t + 1, htHalt, _, ht1Trace, ?_⟩
        simp only [↓reduceIte, Part.mem_map_iff]
        exact ⟨playMove S XFull hdom t, playMove_mem S XFull hdom t, rfl⟩
      have hlen : (fwdHist S XFull XFwd hdom isAbsorbed fwdCoord (t + 1)).length =
          hIn.length + 1 := by simp [fwdHist, habs, hIn]
      rw [hlen, mem_klPlay_succ_iff]
      refine ⟨hIn, fwdCap S XFull XFwd hdom isAbsorbed fwdCoord t, k, q, ih, hStrat, ?_, ?_⟩
      · simp [fwdHist, habs, hIn, k]
      · simp [fwdCap, habs, k, q]

end AbsorptionSimulation

section ShiftRightAndGeneralizedJoin

private lemma zero_mem_playState_or_absCap_eq_one (S : List (ℕ × Bool) →. (ℕ × ℚ)) (X : ℕ → Bool)
    (hdom : ∀ t : ℕ, (klPlay S X t).Dom) (t : ℕ) :
    0 ∈ (playState S X hdom t).1.map Prod.fst ∨
      absCap S X hdom (fun n ↦ decide (n = 0)) t = 1 := by
  induction t with
  | zero => exact Or.inr rfl
  | succ t ih =>
    dsimp only [absCap]
    by_cases h0 : (playMove S X hdom t).1 = 0
    · left; rw [playState_succ_fst, h0]; simp
    · rcases ih with hmem | hone
      · left; rw [playState_succ_fst]; simp [hmem]
      · right; simp [h0, hone]

private lemma absCap_eq_of_zero_mem {O : ℕ → Bool} {S : List (ℕ × Bool) →. (ℕ × ℚ)}
    (hS : IsKLBetStrategyIn O S) (X : ℕ → Bool) (hdom : ∀ t : ℕ, (klPlay S X t).Dom)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (h0 : 0 ∈ (playState S X hdom t₁).1.map Prod.fst) :
    absCap S X hdom (fun n ↦ decide (n = 0)) t₂ =
      absCap S X hdom (fun n ↦ decide (n = 0)) t₁ := by
  induction hle with
  | refl => rfl
  | @step k hk ih =>
    have h0k : 0 ∈ (playState S X hdom k).1.map Prod.fst := by
      clear ih; induction hk with
      | refl => exact h0
      | @step m _ ihm => rw [playState_succ_fst]; simp [ihm]
    have hne : (playMove S X hdom k).1 ≠ 0 := fun hEq ↦ by
      have hh := isScanHistory_of_mem_klPlay hS (playState_mem S X hdom k)
      exact ((isKLBetStrategyIn_iff.mp hS).2 _ _ _ hh (playMove_mem S X hdom k)).1 (hEq ▸ h0k)
    dsimp only [absCap]; simp [hne, ih]

private lemma absCap_pos_of_succeedsKL {O : ℕ → Bool} {S : List (ℕ × Bool) →. (ℕ × ℚ)}
    (hS : IsKLBetStrategyIn O S) {X : ℕ → Bool} (hSuc : SucceedsKL S X)
    (hdom : ∀ t : ℕ, (klPlay S X t).Dom) (isAbsorbed : ℕ → Bool) (t : ℕ) :
    0 < absCap S X hdom isAbsorbed t := by
  refine lt_of_le_of_ne (absCap_nonneg hS X hdom isAbsorbed t) (fun hzero ↦ ?_)
  have hzeroGe : ∀ k ≥ t, absCap S X hdom isAbsorbed k = 0 := fun k hk ↦ by
    induction hk with
    | refl => exact hzero.symm
    | @step m _ ih => dsimp only [absCap]; split_ifs <;> [rw [ih, zero_mul]; exact ih]
  have hplayZero : ∀ k ≥ t, (playState S X hdom k).2 = 0 := fun k hk ↦ by
    rw [playCap_eq_fwdCap_mul_absCap S X X hdom isAbsorbed id id (fun _ _ ↦ rfl) (fun _ ↦ rfl),
      hzeroGe k hk, mul_zero]
  let M : ℚ := (Finset.range t).sum fun j ↦ max (playState S X hdom j).2 0
  obtain ⟨k, h, c, hk, hlt⟩ := hSuc M
  have hcEq : c = (playState S X hdom k).2 :=
    congr_arg Prod.snd (Part.mem_unique hk (playState_mem S X hdom k))
  have hkt : k < t := by
    by_contra! hge
    have hz := hplayZero k hge
    have hMnonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ le_max_right _ 0
    linarith
  have hcle : (playState S X hdom k).2 ≤ M :=
    (le_max_left _ 0).trans (Finset.single_le_sum (f := fun j ↦ max (playState S X hdom j).2 0)
      (fun _ _ ↦ le_max_right _ 0) (Finset.mem_range.mpr hkt))
  linarith

/-- **Right-shift invariance**: if `fun n ↦ X (n + 1)` is `O`-Kolmogorov–Loveland random, then
`X` is also `O`-Kolmogorov–Loveland random. -/
theorem IsKLRandomIn.of_shift {O X : ℕ → Bool}
    (hX : IsKLRandomIn O (fun n ↦ X (n + 1))) : IsKLRandomIn O X := by
  rintro ⟨S, hS, hSuc⟩
  have hdom : ∀ t : ℕ, (klPlay S X t).Dom := (succeedsKL_iff_forall_dom.mp hSuc).1
  let isAbs : ℕ → Bool := fun n ↦ decide (n = 0)
  let absBit : ℕ → Bool := fun _ ↦ X 0
  let fwd : ℕ → ℕ := fun n ↦ n - 1
  let bwd : ℕ → ℕ := fun k ↦ k + 1
  have hisAbs : Computable isAbs :=
    ((PrimrecRel.decide Primrec.eq).to_comp.comp Computable.id (Computable.const 0)).of_eq
      fun _ ↦ rfl
  have habsBit : ComputableIn {seqOracle O} absBit := ComputableIn.const (X 0)
  have hfwd : Computable fwd :=
    (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)).to_comp.of_eq fun _ ↦ rfl
  have hbwdFwd : ∀ n, isAbs n = false → bwd (fwd n) = n := fun n hn ↦ by
    simp only [isAbs, decide_eq_false_iff_not] at hn; dsimp only [bwd, fwd]; omega
  have habsBwd : ∀ k, isAbs (bwd k) = false := fun k ↦ by simp [isAbs, bwd]
  have hfwdBwd : ∀ k, fwd (bwd k) = k := fun k ↦ by simp [fwd, bwd]
  let S' := absorbedStrategy S isAbs absBit fwd
  have hS' : IsKLBetStrategyIn O S' :=
    isKLBetStrategyIn_absorbedStrategy hS hisAbs habsBit hfwd hbwdFwd habsBwd hfwdBwd
  have hevent : ∃ a₀ : ℚ, 0 < a₀ ∧ ∃ N : ℕ, ∀ t ≥ N, absCap S X hdom isAbs t = a₀ := by
    by_cases hex : ∃ t₀ : ℕ, 0 ∈ (playState S X hdom t₀).1.map Prod.fst
    · obtain ⟨t₀, ht₀⟩ := hex
      exact ⟨absCap S X hdom isAbs t₀, absCap_pos_of_succeedsKL hS hSuc hdom isAbs t₀,
        t₀, fun t ht ↦ absCap_eq_of_zero_mem hS X hdom ht ht₀⟩
    · push Not at hex
      exact ⟨1, zero_lt_one, 0, fun t _ ↦
        (zero_mem_playState_or_absCap_eq_one S X hdom t).resolve_left (hex t)⟩
  obtain ⟨a₀, ha₀, N, hN⟩ := hevent
  refine isKLRandomIn_iff.mp hX ⟨S', hS', fun M ↦ ?_⟩
  let M₀ : ℚ := (Finset.range N).sum fun j ↦ max (playState S X hdom j).2 0
  obtain ⟨t, h, c, hk, hlt⟩ := hSuc (max M₀ (a₀ * M))
  have hcEq : c = (playState S X hdom t).2 :=
    congr_arg Prod.snd (Part.mem_unique hk (playState_mem S X hdom t))
  have htN : N ≤ t := by
    by_contra! htlt
    have hcle : (playState S X hdom t).2 ≤ M₀ :=
      (le_max_left _ 0).trans (Finset.single_le_sum (f := fun j ↦ max (playState S X hdom j).2 0)
        (fun _ _ ↦ le_max_right _ 0) (Finset.mem_range.mpr htlt))
    linarith [le_max_left M₀ (a₀ * M)]
  have hcap := playCap_eq_fwdCap_mul_absCap S X (fun n ↦ X (n + 1)) hdom isAbs fwd bwd
    hbwdFwd (fun _ ↦ rfl) t
  rw [hN t htN] at hcap
  have hfwdGt : M < fwdCap S X (fun n ↦ X (n + 1)) hdom isAbs fwd t := by
    have hmul : M * a₀ < fwdCap S X (fun n ↦ X (n + 1)) hdom isAbs fwd t * a₀ := by
      linarith [le_max_right M₀ (a₀ * M)]
    exact lt_of_mul_lt_mul_right hmul ha₀.le
  have hplay := mem_klPlay_absorbedStrategy S X (fun n ↦ X (n + 1)) hdom isAbs absBit fwd bwd
    (fun n hn ↦ by obtain rfl : n = 0 := decide_eq_true_eq.mp hn; rfl) (fun _ ↦ rfl) hbwdFwd t
  exact ⟨_, _, _, hplay, hfwdGt⟩

/-- **One-step shift equivalence**: `IsKLRandomIn O (fun n ↦ X (n + 1)) ↔ IsKLRandomIn O X`. -/
theorem isKLRandomIn_shift_iff {O X : ℕ → Bool} :
    IsKLRandomIn O (fun n ↦ X (n + 1)) ↔ IsKLRandomIn O X :=
  ⟨IsKLRandomIn.of_shift, IsKLRandomIn.shift⟩

/-- **Arbitrary finite shift equivalence**: for every `k : ℕ`,
`IsKLRandomIn O (fun n ↦ X (n + k)) ↔ IsKLRandomIn O X`. -/
theorem isKLRandomIn_shift_add_iff {O X : ℕ → Bool} (k : ℕ) :
    IsKLRandomIn O (fun n ↦ X (n + k)) ↔ IsKLRandomIn O X := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hshift : (fun n ↦ X (n + (k + 1))) = fun n ↦ (fun m ↦ X (m + k)) (n + 1) :=
      funext fun n ↦ congrArg X (by omega)
    rw [hshift]
    exact (isKLRandomIn_shift_iff (O := O) (X := fun m ↦ X (m + k))).trans ih

/-- **Cofinite generalized-join reduction**: if `Z : Set ℕ` is computable, infinite, and has
finite complement `Zᶜ.Finite`, then `IsKLRandomIn X B` implies
`IsKLRandomIn X (generalizedJoin Z A B)`. -/
theorem IsKLRandomIn.generalizedJoin_of_finite_compl {Z : Set ℕ}
    (hZ : ComputablePred (· ∈ Z)) (hZinf : Z.Infinite) (hZcfin : Zᶜ.Finite)
    {X : ℕ → Bool} (A : ℕ → Bool) {B : ℕ → Bool} (hB : IsKLRandomIn X B) :
    IsKLRandomIn X (generalizedJoin Z A B) := by
  let m := hZcfin.toFinset.card
  let π : ℕ → ℕ := fun n ↦ if n < m then Nat.nth (· ∈ Zᶜ) n else Nat.nth (· ∈ Z) (n - m)
  have hZcfin' : (Set.ofPred (· ∈ Zᶜ)).Finite := hZcfin
  have hZinf' : (Set.ofPred (· ∈ Z)).Infinite := hZinf
  have hπComp : Computable π := by
    let L : List ℕ := List.ofFn fun i : Fin m ↦ Nat.nth (· ∈ Zᶜ) i.1
    have hL : Primrec (fun n : ℕ ↦ (L[n]?).getD 0) :=
      Primrec.option_getD_default.comp (Primrec.list_getElem?.comp (Primrec.const L) Primrec.id)
    have hlt : Computable (fun n : ℕ ↦ decide (n < m)) :=
      (PrimrecRel.decide Primrec.nat_lt).to_comp.comp Computable.id (Computable.const m)
    have hnthZ : Computable (fun n : ℕ ↦ Nat.nth (· ∈ Z) (n - m)) :=
      (hZinf.computablePred_iff_computable_nth.mp hZ).comp
        (Primrec.nat_sub.comp Primrec.id (Primrec.const m)).to_comp
    refine (Computable.cond hlt hL.to_comp hnthZ).of_eq fun n ↦ ?_
    by_cases hn : n < m <;> simp [π, hn, L]
  have hπBij : Function.Bijective π := by
    have hcross : ∀ a b, a < m → Nat.nth (· ∈ Zᶜ) a ≠ Nat.nth (· ∈ Z) b := fun a b ha hEq ↦
      Nat.nth_mem_of_lt_card hZcfin' ha (hEq ▸ Nat.nth_mem_of_infinite hZinf' b)
    refine ⟨fun a b hab ↦ ?_, fun y ↦ ?_⟩
    · by_cases ha : a < m <;> by_cases hb : b < m <;> simp only [π, ha, ↓reduceIte, hb] at hab
      · exact Nat.nth_injOn hZcfin' ha hb hab
      · exact absurd hab (hcross a (b - m) ha)
      · exact absurd hab.symm (hcross b (a - m) hb)
      · have hinj := Nat.nth_injective hZinf' hab; omega
    · by_cases hy : y ∈ Z
      · obtain ⟨j, rfl⟩ := (Nat.range_nth_of_infinite hZinf').symm.subset hy
        have hnot : ¬ (m + j < m) := by omega
        exact ⟨m + j, by simp [π, hnot]⟩
      · obtain ⟨n, hn, rfl⟩ := Nat.exists_lt_card_finite_nth_eq hZcfin' hy
        have hn' : n < m := hn
        exact ⟨n, by simp [π, hn']⟩
  have hshift : (fun n ↦ ((generalizedJoin Z A B) ∘ π) (n + m)) = B := by
    funext n; dsimp only [Function.comp_apply, π]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), show n + m - m = n by omega]
    exact generalizedJoin_nth_mem hZinf A B n
  have hBshift : IsKLRandomIn X ((generalizedJoin Z A B) ∘ π) := by
    have h1 := (isKLRandomIn_shift_add_iff (O := X) (X := (generalizedJoin Z A B) ∘ π) m).mp
    rw [hshift] at h1; exact h1 hB
  exact (IsKLRandomIn.comp_bijective hπComp.computableIn hπBij).mp hBshift

/-- **Coinfinite generalized-join equivalence**: for any computable set `Z : Set ℕ` with both
`Z.Infinite` and `Zᶜ.Infinite`,
`IsKLRandomIn X (generalizedJoin Z A B) ↔ IsKLRandomIn X (joinSeq A B)`. -/
theorem isKLRandomIn_generalizedJoin_iff {Z : Set ℕ} (hZ : ComputablePred (· ∈ Z))
    (hZinf : Z.Infinite) (hZcinf : Zᶜ.Infinite) (X A B : ℕ → Bool) :
    IsKLRandomIn X (generalizedJoin Z A B) ↔ IsKLRandomIn X (joinSeq A B) := by
  let π : ℕ → ℕ := fun n ↦
    if n % 2 = 0 then Nat.nth (· ∈ Zᶜ) (n / 2) else Nat.nth (· ∈ Z) (n / 2)
  have hZinf' : (Set.ofPred (· ∈ Z)).Infinite := hZinf
  have hZcinf' : (Set.ofPred (· ∈ Zᶜ)).Infinite := hZcinf
  have hπComp : Computable π := by
    have hmod : Computable (fun n : ℕ ↦ decide (n % 2 = 0)) :=
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
        (Primrec.const 0)).decide.to_comp
    have hdiv : Computable (fun n : ℕ ↦ n / 2) :=
      (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp
    refine (Computable.cond hmod
      ((hZcinf.computablePred_iff_computable_nth.mp hZ.not).comp hdiv)
      ((hZinf.computablePred_iff_computable_nth.mp hZ).comp hdiv)).of_eq fun n ↦ ?_
    by_cases hn : n % 2 = 0 <;> simp [π, hn]
  have hπBij : Function.Bijective π := by
    have hcross : ∀ a b, Nat.nth (· ∈ Zᶜ) a ≠ Nat.nth (· ∈ Z) b := fun a b h ↦
      Nat.nth_mem_of_infinite hZcinf' a (h ▸ Nat.nth_mem_of_infinite hZinf' b)
    refine ⟨fun m n hmn ↦ ?_, fun y ↦ ?_⟩
    · obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' m <;> obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
      · have hm : (2 * j) % 2 = 0 ∧ (2 * k) % 2 = 0 := ⟨by omega, by omega⟩
        simp only [π, hm.1, ↓reduceIte, hm.2,
          Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hmn
        rw [(Nat.nth_strictMono hZcinf').injective hmn]
      · have hm : (2 * j) % 2 = 0 ∧ (2 * k + 1) % 2 ≠ 0 := ⟨by omega, by omega⟩
        simp only [π, hm.1, ↓reduceIte, hm.2] at hmn; exact absurd hmn (hcross _ _)
      · have hm : (2 * j + 1) % 2 ≠ 0 ∧ (2 * k) % 2 = 0 := ⟨by omega, by omega⟩
        simp only [π, hm.1, ↓reduceIte, hm.2] at hmn; exact absurd hmn.symm (hcross _ _)
      · have hm : (2 * j + 1) % 2 ≠ 0 ∧ (2 * k + 1) % 2 ≠ 0 ∧
            (2 * j + 1) / 2 = j ∧ (2 * k + 1) / 2 = k := ⟨by omega, by omega, by omega, by omega⟩
        simp only [π, hm.1, ↓reduceIte, hm.2.1, hm.2.2.1, hm.2.2.2] at hmn
        rw [(Nat.nth_strictMono hZinf').injective hmn]
    · by_cases hy : y ∈ Z
      · obtain ⟨k, rfl⟩ := (Nat.range_nth_of_infinite hZinf').symm.subset hy
        have hdiv : (2 * k + 1) / 2 = k := by omega
        exact ⟨2 * k + 1, by simp [π, hdiv]⟩
      · obtain ⟨k, rfl⟩ := (Nat.range_nth_of_infinite hZcinf').symm.subset hy
        have hm : (2 * k) % 2 = 0 := by omega
        exact ⟨2 * k, by simp [π, hm]⟩
  have hcomp : (generalizedJoin Z A B) ∘ π = joinSeq A B := by
    ext n; obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · have hm : (2 * k) % 2 = 0 := by omega
      dsimp only [Function.comp_apply, π]; simp only [hm, ↓reduceIte]
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2), joinSeq_two_mul]
      exact generalizedJoin_nth_compl hZcinf A B k
    · have hm : (2 * k + 1) % 2 ≠ 0 ∧ (2 * k + 1) / 2 = k := ⟨by omega, by omega⟩
      dsimp only [Function.comp_apply, π]
      simp only [hm.1, ↓reduceIte, hm.2, joinSeq_two_mul_add_one]
      exact generalizedJoin_nth_mem hZinf A B k
  rw [← hcomp]
  exact (IsKLRandomIn.comp_bijective hπComp.computableIn hπBij).symm

end ShiftRightAndGeneralizedJoin

section GeneralizedJoinTheorem

private lemma not_isKLRandomIn_left_of_even_unbounded {X A B : ℕ → Bool}
    {S : List (ℕ × Bool) →. (ℕ × ℚ)} (hS : IsKLBetStrategyIn X S)
    (hdom : ∀ t : ℕ, (klPlay S (joinSeq A B) t).Dom)
    (hunb : ∀ M : ℚ, ∃ t : ℕ,
      M < fwdCap S (joinSeq A B) A hdom (fun n ↦ decide (n % 2 ≠ 0)) (· / 2) t) :
    ¬ IsKLRandomIn (joinSeq B X) A := by
  have hS' : IsKLBetStrategyIn (joinSeq B X) S :=
    hS.of_turingReducible (turingReducible_right_joinSeq B X)
  let isAbs : ℕ → Bool := fun n ↦ decide (n % 2 ≠ 0)
  let absBit : ℕ → Bool := fun n ↦ B (n / 2)
  let fwd : ℕ → ℕ := fun n ↦ n / 2
  let bwd : ℕ → ℕ := fun k ↦ 2 * k
  have hisAbs : Computable isAbs :=
    (Primrec.not.comp ((PrimrecRel.decide Primrec.eq).comp
      (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0))).to_comp.of_eq
      fun _ ↦ rfl
  have hBComp : ComputableIn {seqOracle (joinSeq B X)} B :=
    ((computableIn_self (joinSeq B X)).comp Primrec.nat_double.computableIn).of_eq fun k ↦ by simp
  have habsBit : ComputableIn {seqOracle (joinSeq B X)} absBit :=
    (hBComp.comp (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp.computableIn).of_eq
      fun _ ↦ rfl
  have hfwd : Computable fwd :=
    (Primrec.nat_div.comp Primrec.id (Primrec.const 2)).to_comp.of_eq fun _ ↦ rfl
  have hAbsBit : ∀ n, isAbs n = true → absBit n = joinSeq A B n := fun n hn ↦ by
    simp only [isAbs, decide_eq_true_eq] at hn
    have hnEq : 2 * (n / 2) + 1 = n ∧ (2 * (n / 2) + 1) / 2 = n / 2 := ⟨by omega, by omega⟩
    dsimp only [absBit]; rw [← hnEq.1, joinSeq_two_mul_add_one, hnEq.2]
  have hFwdBit : ∀ k, A k = joinSeq A B (bwd k) := fun k ↦ by simp [bwd]
  have hbwdFwd : ∀ n, isAbs n = false → bwd (fwd n) = n := fun n hn ↦ by
    simp only [isAbs, decide_eq_false_iff_not, not_not] at hn; dsimp only [bwd, fwd]; omega
  have habsBwd : ∀ k, isAbs (bwd k) = false := fun k ↦ by simp [isAbs, bwd]
  have hfwdBwd : ∀ k, fwd (bwd k) = k := fun k ↦ by simp [fwd, bwd]
  let S_even := absorbedStrategy S isAbs absBit fwd
  have hSeven : IsKLBetStrategyIn (joinSeq B X) S_even :=
    isKLBetStrategyIn_absorbedStrategy hS' hisAbs habsBit hfwd hbwdFwd habsBwd hfwdBwd
  refine fun hA ↦ isKLRandomIn_iff.mp hA ⟨S_even, hSeven, fun M ↦ ?_⟩
  obtain ⟨t, ht⟩ := hunb M
  exact ⟨_, _, _, mem_klPlay_absorbedStrategy S (joinSeq A B) A hdom isAbs absBit fwd bwd
    hAbsBit hFwdBit hbwdFwd t, ht⟩

private def swapParity (n : ℕ) : ℕ := if n % 2 = 0 then n + 1 else n - 1

private lemma swapParity_involutive : Function.Involutive swapParity := fun n ↦ by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h1 : (2 * k) % 2 = 0 := by omega
    simp [swapParity, h1]
  · have h1 : (2 * k + 1) - 1 = 2 * k ∧ (2 * k) % 2 = 0 := ⟨by omega, by omega⟩
    simp [swapParity, h1.1, h1.2]

private def swapParityEquiv : ℕ ≃ ℕ :=
  ⟨swapParity, swapParity, swapParity_involutive, swapParity_involutive⟩

@[simp] private lemma swapParityEquiv_apply (n : ℕ) : swapParityEquiv n = swapParity n := rfl
@[simp] private lemma swapParityEquiv_symm_apply (n : ℕ) :
    swapParityEquiv.symm n = swapParity n := rfl

private lemma computable_swapParity : Computable swapParity := by
  have hmod : Primrec (fun n : ℕ ↦ decide (n % 2 = 0)) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2)) (Primrec.const 0)).decide
  refine (Primrec.cond hmod Primrec.succ Primrec.pred).to_comp.of_eq fun n ↦ ?_
  by_cases hn : n % 2 = 0 <;> simp [swapParity, hn]

private lemma joinSeq_comp_swapParity (A B : ℕ → Bool) :
    (joinSeq A B) ∘ swapParityEquiv = joinSeq B A := by
  ext n; obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hm : (2 * k) % 2 = 0 := by omega
    simp [swapParity, hm]
  · have hsub : (2 * k + 1) - 1 = 2 * k := by omega
    simp [swapParity, hsub]

private lemma fwdCap_pullback_swapParity (S : List (ℕ × Bool) →. (ℕ × ℚ)) (A B : ℕ → Bool)
    (hdom : ∀ t : ℕ, (klPlay S (joinSeq A B) t).Dom)
    (hdom' : ∀ t : ℕ, (klPlay (pullbackStrategy swapParityEquiv S) (joinSeq B A) t).Dom)
    (t : ℕ) :
    fwdCap (pullbackStrategy swapParityEquiv S) (joinSeq B A) B hdom'
      (fun n ↦ decide (n % 2 ≠ 0)) (· / 2) t =
      absCap S (joinSeq A B) hdom (fun n ↦ decide (n % 2 ≠ 0)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hplay : (mapHist swapParityEquiv.symm (playState S (joinSeq A B) hdom t).1,
        (playState S (joinSeq A B) hdom t).2) ∈
        klPlay (pullbackStrategy swapParityEquiv S) (joinSeq B A) t := by
      have hp := mem_klPlay_pullbackStrategy swapParityEquiv S (joinSeq A B) t
        (playState_mem S (joinSeq A B) hdom t)
      rwa [joinSeq_comp_swapParity] at hp
    have hstEq := Part.mem_unique hplay
      (playState_mem (pullbackStrategy swapParityEquiv S) (joinSeq B A) hdom' t)
    have hinv : mapHist swapParityEquiv
        (mapHist swapParityEquiv.symm (playState S (joinSeq A B) hdom t).1) =
        (playState S (joinSeq A B) hdom t).1 := by
      rw [mapHist_comp, show ((swapParityEquiv : ℕ → ℕ) ∘ swapParityEquiv.symm) = id from
        funext swapParityEquiv.apply_symm_apply, mapHist_id]
    have hmvMem : (swapParityEquiv.symm (playMove S (joinSeq A B) hdom t).1,
        (playMove S (joinSeq A B) hdom t).2) ∈
        pullbackStrategy swapParityEquiv S
          (playState (pullbackStrategy swapParityEquiv S) (joinSeq B A) hdom' t).1 := by
      rw [← congr_arg Prod.fst hstEq]
      simp only [pullbackStrategy, Part.mem_map_iff, Prod.exists, Prod.mk.injEq, hinv]
      exact ⟨_, _, playMove_mem S (joinSeq A B) hdom t, rfl, rfl⟩
    have hmvEq : playMove (pullbackStrategy swapParityEquiv S) (joinSeq B A) hdom' t =
        (swapParityEquiv.symm (playMove S (joinSeq A B) hdom t).1,
          (playMove S (joinSeq A B) hdom t).2) :=
      Part.mem_unique (playMove_mem _ _ hdom' t) hmvMem
    dsimp only [fwdCap, absCap]; rw [hmvEq, ih]
    obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' (playMove S (joinSeq A B) hdom t).1
    · have h1 : (2 * k) % 2 = 0 := by omega
      have h2 : (swapParity (2 * k)) % 2 ≠ 0 := by simp [swapParity, h1]
      simp [hk, h1, h2]
    · have h2 : swapParity (2 * k + 1) = 2 * k ∧ (2 * k) % 2 = 0 := ⟨by simp [swapParity], by omega⟩
      simp [hk, h2.1, h2.2]

/-- **Relativized Merkle–Miller–Nies–Reimann–Stephan Parity-Join Theorem**: if `A` is
Kolmogorov–Loveland random relative to `joinSeq B X` and `B` is Kolmogorov–Loveland random
relative to `joinSeq A X`, then `joinSeq A B` is Kolmogorov–Loveland random relative to `X`. -/
theorem IsKLRandomIn.joinSeq_of_klRandomIn_joinSeq {A B X : ℕ → Bool}
    (hA : IsKLRandomIn (joinSeq B X) A) (hB : IsKLRandomIn (joinSeq A X) B) :
    IsKLRandomIn X (joinSeq A B) := by
  rintro ⟨S, hS, hSuc⟩
  have hdom : ∀ t : ℕ, (klPlay S (joinSeq A B) t).Dom := (succeedsKL_iff_forall_dom.mp hSuc).1
  let isOdd : ℕ → Bool := fun n ↦ decide (n % 2 ≠ 0)
  by_cases heven : ∀ M : ℚ, ∃ t : ℕ, M < fwdCap S (joinSeq A B) A hdom isOdd (· / 2) t
  · exact not_isKLRandomIn_left_of_even_unbounded hS hdom heven hA
  · push Not at heven; obtain ⟨M₁, hM₁⟩ := heven
    have hoddUnb : ∀ M : ℚ, ∃ t : ℕ, M < absCap S (joinSeq A B) hdom isOdd t := fun M ↦ by
      let M' := max M₁ 1
      have hM' : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M₁ 1)
      obtain ⟨t, h, c, hk, hlt⟩ := hSuc (M' * max M 1)
      have hcEq : c = (playState S (joinSeq A B) hdom t).2 :=
        congr_arg Prod.snd (Part.mem_unique hk (playState_mem S (joinSeq A B) hdom t))
      have hcap := playCap_eq_fwdCap_mul_absCap S (joinSeq A B) A hdom isOdd (· / 2) (2 * ·)
        (fun n hn ↦ by simp only [isOdd, decide_eq_false_iff_not, not_not] at hn; omega)
        (fun k ↦ by simp) t
      have hmulLe : (playState S (joinSeq A B) hdom t).2 ≤
          M' * absCap S (joinSeq A B) hdom isOdd t := by
        rw [hcap]
        exact mul_le_mul_of_nonneg_right ((hM₁ t).trans (le_max_left M₁ 1))
          (absCap_nonneg hS (joinSeq A B) hdom isOdd t)
      have hlt' : M' * max M 1 < M' * absCap S (joinSeq A B) hdom isOdd t := by linarith
      exact ⟨t, lt_of_le_of_lt (le_max_left M 1) (lt_of_mul_lt_mul_left hlt' hM'.le)⟩
    let S_swap := pullbackStrategy swapParityEquiv S
    have hSswap : IsKLBetStrategyIn X S_swap :=
      isKLBetStrategyIn_pullbackStrategy swapParityEquiv computable_swapParity.computableIn
        computable_swapParity.computableIn hS
    have hdom' : ∀ t : ℕ, (klPlay S_swap (joinSeq B A) t).Dom := fun t ↦ by
      have hp := mem_klPlay_pullbackStrategy swapParityEquiv S (joinSeq A B) t
        (playState_mem S (joinSeq A B) hdom t)
      rw [joinSeq_comp_swapParity] at hp; exact Part.dom_iff_mem.mpr ⟨_, hp⟩
    have heven' : ∀ M : ℚ, ∃ t : ℕ, M < fwdCap S_swap (joinSeq B A) B hdom' isOdd (· / 2) t :=
      fun M ↦ let ⟨t, ht⟩ := hoddUnb M
        ⟨t, (fwdCap_pullback_swapParity S A B hdom hdom' t).symm ▸ ht⟩
    exact not_isKLRandomIn_left_of_even_unbounded hSswap hdom' heven' hB

/-- **Relativized Merkle–Miller–Nies–Reimann–Stephan Generalized-Join Theorem**: for any
infinite computable set `Z : Set ℕ` (whether coinfinite or cofinite), if
`IsKLRandomIn (joinSeq B X) A` and `IsKLRandomIn (joinSeq A X) B`, then
`IsKLRandomIn X (generalizedJoin Z A B)`. -/
theorem IsKLRandomIn.generalizedJoin_of_klRandomIn_joinSeq {Z : Set ℕ}
    (hZ : ComputablePred (· ∈ Z)) (hZinf : Z.Infinite) {A B X : ℕ → Bool}
    (hA : IsKLRandomIn (joinSeq B X) A) (hB : IsKLRandomIn (joinSeq A X) B) :
    IsKLRandomIn X (generalizedJoin Z A B) := by
  by_cases hZc : Zᶜ.Infinite
  · exact (isKLRandomIn_generalizedJoin_iff hZ hZinf hZc X A B).mpr
      (IsKLRandomIn.joinSeq_of_klRandomIn_joinSeq hA hB)
  · exact IsKLRandomIn.generalizedJoin_of_finite_compl hZ hZinf (Set.not_infinite.mp hZc) A
      (hB.of_turingReducible (turingReducible_right_joinSeq A X))

/-- **Unrelativized Merkle–Miller–Nies–Reimann–Stephan Parity-Join Theorem**: if `A` is
Kolmogorov–Loveland random relative to `B` and `B` is Kolmogorov–Loveland random relative to
`A`, then `joinSeq A B` is Kolmogorov–Loveland random. -/
theorem IsKLRandom.joinSeq_of_klRandomIn {A B : ℕ → Bool}
    (hA : IsKLRandomIn B A) (hB : IsKLRandomIn A B) : IsKLRandom (joinSeq A B) := by
  have hred (Y : ℕ → Bool) : seqOracle (joinSeq Y (fun _ ↦ false)) ≤ᵀ seqOracle Y :=
    turingReducible_joinSeq_iff.mpr
      ⟨TuringReducible.refl _, by rw [seqOracle_const_false]; exact Set.empty_turingReducible _⟩
  exact isKLRandom_iff.mpr (IsKLRandomIn.joinSeq_of_klRandomIn_joinSeq
    (hA.of_turingReducible (hred B)) (hB.of_turingReducible (hred A)))

/-- Non-vacuity witness: for every oracle `X : ℕ → Bool`, there exist sequences `A, B : ℕ → Bool`
whose parity join `joinSeq A B` is `X`-Kolmogorov–Loveland random. -/
theorem exists_isKLRandomIn_joinSeq (X : ℕ → Bool) :
    ∃ A B : ℕ → Bool, IsKLRandomIn X (joinSeq A B) := by
  obtain ⟨Z, hZ⟩ := exists_isMartinLofRandomIn X
  exact ⟨evenHalf Z, oddHalf Z, (joinSeq_evenHalf_oddHalf Z).symm ▸ hZ.isKLRandomIn⟩

/-- Non-vacuity witness: there exist sequences `A, B : ℕ → Bool` satisfying `IsKLRandomIn B A`
and `IsKLRandomIn A B`, and hence `IsKLRandom (joinSeq A B)`. -/
theorem exists_isKLRandom_joinSeq :
    ∃ A B : ℕ → Bool, IsKLRandomIn B A ∧ IsKLRandomIn A B ∧ IsKLRandom (joinSeq A B) := by
  obtain ⟨A, B, hAB⟩ := exists_isMartinLofRandom_joinSeq
  have hBA : IsKLRandomIn A B := (van_lambalgen_iff.mp hAB).2.isKLRandomIn
  have hAB' : IsKLRandomIn B A := (van_lambalgen_symm_iff.mp hAB).2.isKLRandomIn
  exact ⟨A, B, hAB', hBA, IsKLRandom.joinSeq_of_klRandomIn hAB' hBA⟩

private def selfJoinBound (h : List (ℕ × Bool)) : ℕ :=
  h.foldl (fun acc p ↦ max acc (p.1 + 1)) 0

private lemma le_selfJoinBound (h : List (ℕ × Bool)) :
    ∀ p ∈ h, p.1 + 1 ≤ selfJoinBound h := by
  suffices hs : ∀ init : ℕ, init ≤ h.foldl (fun acc q ↦ max acc (q.1 + 1)) init ∧
      ∀ q ∈ h, q.1 + 1 ≤ h.foldl (fun acc r ↦ max acc (r.1 + 1)) init from (hs 0).2
  induction h with
  | nil => simp
  | cons hd tl ih =>
    intro init; obtain ⟨hinit, hmem⟩ := ih (max init (hd.1 + 1))
    refine ⟨(le_max_left init _).trans hinit, fun q hq ↦ ?_⟩
    rcases List.mem_cons.mp hq with rfl | htl
    · exact (le_max_right init _).trans hinit
    · exact hmem q htl

private def selfJoinStrat (h : List (ℕ × Bool)) : ℕ × ℚ :=
  (if h.map Prod.fst = List.range h.length then h.length else selfJoinBound h,
   if h.length % 2 = 0 then (1 / 2 : ℚ) else if (h[h.length - 1]?.getD (0, false)).2 then 0 else 1)

private lemma computable_selfJoinStrat : Computable selfJoinStrat := by
  have hbound : Primrec selfJoinBound :=
    Primrec.list_foldl Primrec.id (Primrec.const 0)
      (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.succ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))).to₂
  have hmapFst : Computable (fun h : List (ℕ × Bool) ↦ h.map Prod.fst) :=
    (Primrec.list_map Primrec.id (Primrec.fst.comp Primrec.snd).to₂).to_comp
  have hisRange : Computable (fun h : List (ℕ × Bool) ↦
      decide (h.map Prod.fst = List.range h.length)) :=
    ((PrimrecRel.decide Primrec.eq).to_comp.comp
      hmapFst (Primrec.list_range.comp Primrec.list_length).to_comp).of_eq fun _ ↦ rfl
  have hn : Computable (fun h : List (ℕ × Bool) ↦
      if h.map Prod.fst = List.range h.length then h.length else selfJoinBound h) :=
    (Computable.cond hisRange Primrec.list_length.to_comp hbound.to_comp).of_eq fun h ↦ by
      by_cases hEq : h.map Prod.fst = List.range h.length <;> simp [hEq]
  have heven : Computable (fun h : List (ℕ × Bool) ↦ decide (h.length % 2 = 0)) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.list_length (Primrec.const 2))
      (Primrec.const 0)).decide.to_comp
  have hlast : Computable (fun h : List (ℕ × Bool) ↦ (h[h.length - 1]?.getD (0, false)).2) :=
    (Primrec.snd.comp (Primrec.option_getD_default.comp
      (Primrec.list_getElem?.comp Primrec.id
        (Primrec.nat_sub.comp Primrec.list_length (Primrec.const 1))))).to_comp
  have hq : Computable (fun h : List (ℕ × Bool) ↦
      if h.length % 2 = 0 then (1 / 2 : ℚ)
      else if (h[h.length - 1]?.getD (0, false)).2 then 0 else 1) :=
    (Computable.cond heven (Computable.const (1 / 2 : ℚ))
      (Computable.cond hlast (Computable.const (0 : ℚ)) (Computable.const (1 : ℚ)))).of_eq
      fun h ↦ by
        by_cases he : h.length % 2 = 0
        · simp [he]
        · cases (h[h.length - 1]?.getD (0, false)).2 <;> simp [he]
  exact (hn.pair hq).of_eq fun _ ↦ rfl

/-- Sharpness witness: for every oracle `X : ℕ → Bool` and sequence `A : ℕ → Bool`, the self-join
`joinSeq A A` is never `X`-Kolmogorov–Loveland random. -/
theorem not_isKLRandomIn_joinSeq_self (X A : ℕ → Bool) :
    ¬ IsKLRandomIn X (joinSeq A A) := by
  let B : List (ℕ × Bool) →. (ℕ × ℚ) := fun h ↦ Part.some (selfJoinStrat h)
  have hB : IsKLBetStrategyIn X B := by
    refine isKLBetStrategyIn_iff.mpr ⟨computable_selfJoinStrat.computableIn, fun h n q _ hnq ↦ ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Part.mem_some_iff.mp hnq).symm
    refine ⟨?_, by split_ifs; all_goals norm_num⟩
    split_ifs with hEq
    · rw [hEq, List.mem_range]; exact lt_irrefl _
    · rintro hmem; rcases List.mem_map.mp hmem with ⟨p, hp, hpEq⟩
      exact absurd (hpEq ▸ le_selfJoinBound h p hp) (Nat.not_succ_le_self _)
  have hplay : ∀ k : ℕ,
      ((List.range k).map (fun i ↦ (i, joinSeq A A i)), (2 : ℚ) ^ (k / 2)) ∈
        klPlay B (joinSeq A A) k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [mem_klPlay_succ_iff]
      let h := (List.range k).map (fun i ↦ (i, joinSeq A A i))
      have hfst : h.map Prod.fst = List.range k ∧ h.length = k :=
        ⟨by simp [h, List.map_map, Function.comp_def], by simp [h]⟩
      have hnEq : (selfJoinStrat h).1 = k := by simp [selfJoinStrat, hfst.1, hfst.2]
      refine ⟨h, (2 : ℚ) ^ (k / 2), (selfJoinStrat h).1, (selfJoinStrat h).2, ih,
        Part.mem_some _, by rw [hnEq]; simp [h, List.range_succ], ?_⟩
      rw [hnEq]; obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' k
      · have he : h.length % 2 = 0 ∧ (2 * m) / 2 = m ∧ (2 * m + 1) / 2 = m :=
          ⟨by rw [hfst.2]; omega, by omega, by omega⟩
        have hqEq : (selfJoinStrat h).2 = 1 / 2 := by simp [selfJoinStrat, he.1]
        rw [hqEq, he.2.1, he.2.2]; cases joinSeq A A (2 * m) <;> simp [stepFactor]; norm_num
      · have ho : h.length % 2 ≠ 0 ∧ 2 * m < h.length ∧ h.length - 1 = 2 * m :=
          ⟨by rw [hfst.2]; omega, by rw [hfst.2]; omega, by rw [hfst.2]; omega⟩
        have hlastEq : (h[h.length - 1]?.getD (0, false)).2 = A m := by
          rw [ho.2.2, List.getElem?_eq_getElem ho.2.1, Option.getD_some]; simp [h]
        have hqEq : (selfJoinStrat h).2 = if A m then 0 else 1 := by
          simp only [selfJoinStrat, ho.1, ↓reduceIte, hlastEq]
        rw [hqEq, show (2 * m + 1) / 2 = m by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega]
        cases hAm : A m <;> simp [stepFactor, hAm, pow_succ]
  refine fun hkl ↦ isKLRandomIn_iff.mp hkl ⟨B, hB, fun M ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hlt : M < (2 : ℚ) ^ ((2 * n) / 2) := by
    rw [show (2 * n) / 2 = n by omega]; exact hn.trans (by exact_mod_cast Nat.lt_two_pow_self)
  exact ⟨2 * n, (List.range (2 * n)).map (fun i ↦ (i, joinSeq A A i)),
    (2 : ℚ) ^ ((2 * n) / 2), hplay (2 * n), hlt⟩

end GeneralizedJoinTheorem

end PaperLib.Computability
