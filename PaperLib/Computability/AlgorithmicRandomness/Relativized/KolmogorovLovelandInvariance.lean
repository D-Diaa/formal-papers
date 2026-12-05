module

public import PaperLib.Computability.AlgorithmicRandomness.Relativized.KolmogorovLoveland
public import PaperLib.Computability.AlgorithmicRandomness.Relativized.VanLambalgen

import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Bijection, Shift Invariance, and the Open van Lambalgen Question for KL Randomness

This module proves invariance of relativized Kolmogorov–Loveland randomness ($\mathrm{KLR}^O$)
under $O$-computable equivalences, $O$-computable bijections, and left coordinate shifts, and
records the open van Lambalgen conjecture for Kolmogorov–Loveland randomness:

- `PaperLib.Computability.IsKLRandomIn.comp_equiv`,
  `PaperLib.Computability.isKLRandomIn_comp_equiv_iff`,
  `PaperLib.Computability.IsKLRandomIn.comp_bijective`: precomposing `X : ℕ → Bool` with any
  `O`-computable bijection `π : ℕ → ℕ` preserves `IsKLRandomIn O`.
- `PaperLib.Computability.IsKLRandomIn.shift`: shifting coordinates by `n ↦ n + 1` preserves
  `IsKLRandomIn O`.
- `PaperLib.Computability.KolmogorovLovelandVanLambalgenConjecture`,
  `PaperLib.Computability.kolmogorovLovelandVanLambalgenConjecture_def`,
  `PaperLib.Computability.kolmogorovLovelandVanLambalgenConjecture_iff`: the open question whether
  van Lambalgen's theorem holds for Kolmogorov–Loveland randomness.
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
  cases hdec : decode (α := α) n with
  | none =>
    have h1 : (optLeft n : Part ℕ) = Part.none := by dsimp only [optLeft]; rw [hdec]; rfl
    have h2 : ((decode (α := α) n : Option α) : Part α) = Part.none := by rw [hdec]; rfl
    have hpair_none : Nat.pair <$> (optLeft n : Part ℕ) <*>
        (Part.bind (decode (α := α) n : Part α) fun a ↦ (f a).map encode) = Part.none := by
      rw [h1]; simp [Seq.seq]
    have hlhs : ((Nat.pair <$> (optLeft n : Part ℕ) <*>
        (Part.bind (decode (α := α) n : Part α) fun a ↦ (f a).map encode)).bind fun m ↦
          (decAB m : Part ℕ).bind fun k ↦
            Part.bind (decode (α := α × β) k) fun (p : α × β) ↦ (g p.1 p.2).map encode) =
        Part.none := by
      rw [hpair_none, Part.bind_none]
    have hrhs : (Part.bind (decode (α := α) n : Part α) fun a ↦ ((f a).bind (g a)).map encode) =
        Part.none := by
      rw [h2, Part.bind_none]
    simpa [hdec] using hlhs.trans hrhs.symm
  | some a =>
    have hm1 : (optLeft n : Part ℕ) = Part.some (encode a) := by
      dsimp only [optLeft]; rw [hdec]; rfl
    have hm2 : (Part.bind (decode (α := α) n : Part α) fun x ↦ (f x).map encode) =
        (f a).map encode := by
      rw [show (decode (α := α) n : Part α) = Part.some a by rw [hdec]; rfl, Part.bind_some]
    have hrhs : (Part.bind (decode (α := α) n : Part α) fun x ↦ ((f x).bind (g x)).map encode) =
        ((f a).bind (g a)).map encode := by
      rw [show (decode (α := α) n : Part α) = Part.some a by rw [hdec]; rfl, Part.bind_some]
    have hpair_some : (Nat.pair <$> (optLeft n : Part ℕ) <*>
        (Part.bind (decode (α := α) n : Part α) fun a ↦ (f a).map encode)) =
        (f a).map (fun b ↦ Nat.pair (encode a) (encode b)) := by
      rw [hm1, hm2]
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
      rw [hpair_some]
      apply Part.ext; intro c
      rw [Part.mem_bind_iff, Part.mem_map_iff]
      constructor
      · rintro ⟨m, hm, hm_tail⟩
        rw [Part.mem_map_iff] at hm; obtain ⟨b, hb, rfl⟩ := hm
        rw [Part.mem_bind_iff] at hm_tail; obtain ⟨k, hk, hk_tail⟩ := hm_tail
        have hkab : k = encode (a, b) := by
          have hk' : (decAB (Nat.pair (encode a) (encode b)) : Part ℕ) =
              Part.some (encode (a, b)) := by
            simp [decAB, Nat.unpair_pair, Encodable.encodek]
          rw [hk'] at hk; exact Part.mem_some_iff.mp hk
        subst hkab
        rw [Part.mem_bind_iff] at hk_tail; obtain ⟨p, hp, hc'⟩ := hk_tail
        have hpa : p = (a, b) := by
          have hdec_p : (decode (α := α × β) (encode (a, b)) : Part (α × β)) =
              Part.some (a, b) := by
            simp [Encodable.encodek]
          rw [hdec_p] at hp; exact Part.mem_some_iff.mp hp
        subst hpa
        rw [Part.mem_map_iff] at hc'; obtain ⟨c', hc'', rfl⟩ := hc'
        exact ⟨c', Part.mem_bind_iff.mpr ⟨b, hb, hc''⟩, rfl⟩
      · rintro ⟨c', hc', rfl⟩
        have hc'_bind : c' ∈ Part.bind (f a) (fun b ↦ g a b) := hc'
        rw [Part.mem_bind_iff] at hc'_bind; obtain ⟨b, hb, hcb⟩ := hc'_bind
        refine ⟨Nat.pair (encode a) (encode b), Part.mem_map _ hb, ?_⟩
        rw [Part.mem_bind_iff]
        refine ⟨encode (a, b), ?_, ?_⟩
        · have hk' : (decAB (Nat.pair (encode a) (encode b)) : Part ℕ) =
              Part.some (encode (a, b)) := by
            simp [decAB, Nat.unpair_pair, Encodable.encodek]
          rw [hk']; exact Part.mem_some _
        · rw [Part.mem_bind_iff]
          refine ⟨(a, b), ?_, Part.mem_map encode hcb⟩
          rw [show (decode (α := α × β) (encode (a, b)) : Part (α × β)) = Part.some (a, b) by
            simp [Encodable.encodek]]
          exact Part.mem_some _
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
  have hprimStepNat : Nat.RecursiveIn O (fun q ↦ (decStep q : Part ℕ)) :=
    (nat_partrec_ofOption hprimStep).recursiveIn
  have hg_nat : Nat.RecursiveIn O gStep := Nat.RecursiveIn.comp hg hprimStepNat
  have hrec := Nat.RecursiveIn.prec hf hg_nat
  have haux : ∀ (a : α) (t : ℕ),
      Nat.rec (fNat (encode a))
        (fun y (IH : Part ℕ) ↦ IH >>= fun i ↦ gStep (Nat.pair (encode a) (Nat.pair y i))) t =
        (Nat.rec (motive := fun _ ↦ Part β) (f a) (fun _ ih ↦ ih.bind (g a)) t).map encode := by
    intro a t
    induction t with
    | zero => simp [fNat, Encodable.encodek]
    | succ t ih =>
      change (Nat.rec (fNat (encode a))
          (fun y IH ↦ IH >>= fun i ↦ gStep (Nat.pair (encode a) (Nat.pair y i))) t) >>=
          (fun i ↦ gStep (Nat.pair (encode a) (Nat.pair t i))) =
        ((Nat.rec (motive := fun _ ↦ Part β) (f a) (fun _ ih ↦ ih.bind (g a)) t).bind
          (g a)).map encode
      rw [ih]
      apply Part.ext
      intro c
      have hsub : ((Part.map encode (Nat.rec (motive := fun _ ↦ Part β) (f a)
            (fun _ ih ↦ ih.bind (g a)) t)).bind
          fun i ↦ gStep (Nat.pair (encode a) (Nat.pair t i))) =
          (Nat.rec (motive := fun _ ↦ Part β) (f a) (fun _ ih ↦ ih.bind (g a)) t).bind
            (fun b ↦ gStep (Nat.pair (encode a) (Nat.pair t (encode b)))) := by
        apply Part.ext; intro x
        rw [Part.mem_bind_iff, Part.mem_bind_iff]
        constructor
        · rintro ⟨i, hi, hx⟩
          rw [Part.mem_map_iff] at hi
          obtain ⟨b, hb, rfl⟩ := hi
          exact ⟨b, hb, hx⟩
        · rintro ⟨b, hb, hx⟩
          exact ⟨encode b, Part.mem_map _ hb, hx⟩
      rw [Part.bind_eq_bind, hsub, Part.mem_bind_iff, Part.mem_map_iff]
      constructor
      · rintro ⟨b, hb, hc'⟩
        have hdecS : decStep (Nat.pair (encode a) (Nat.pair t (encode b))) =
            some (encode (a, b)) := by
          simp [decStep, Encodable.encodek]
        rw [show gStep (Nat.pair (encode a) (Nat.pair t (encode b))) =
            (g a b).map encode from by simp [gStep, hdecS, Encodable.encodek]] at hc'
        obtain ⟨c', hc'', rfl⟩ := (Part.mem_map_iff encode).mp hc'
        exact ⟨c', Part.mem_bind_iff.mpr ⟨b, hb, hc''⟩, rfl⟩
      · rintro ⟨c', hc', rfl⟩
        have hc'_bind : c' ∈ Part.bind (Nat.rec (motive := fun _ ↦ Part β) (f a)
            (fun _ ih ↦ ih.bind (g a)) t) (fun b ↦ g a b) := hc'
        rw [Part.mem_bind_iff] at hc'_bind
        obtain ⟨b, hb, hc''⟩ := hc'_bind
        refine ⟨b, hb, ?_⟩
        have hdecS : decStep (Nat.pair (encode a) (Nat.pair t (encode b))) =
            some (encode (a, b)) := by
          simp [decStep, Encodable.encodek]
        rw [show gStep (Nat.pair (encode a) (Nat.pair t (encode b))) =
            (g a b).map encode from by simp [gStep, hdecS, Encodable.encodek]]
        exact Part.mem_map encode hc''
  let decPair : ℕ → Option ℕ := fun p ↦
    (decode (α := α × ℕ) p).map fun at_ ↦ Nat.pair (encode at_.1) at_.2
  have hprimPair : Primrec decPair :=
    Primrec.option_map Primrec.decode
      (Primrec₂.natPair.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  have hprimPairNat : Nat.RecursiveIn O (fun p ↦ (decPair p : Part ℕ)) :=
    (nat_partrec_ofOption hprimPair).recursiveIn
  refine (Nat.RecursiveIn.comp hrec hprimPairNat).of_eq fun p ↦ ?_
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
        Part.none := by
      rw [h2, Part.bind_none]
    simpa [hp] using hlhs.trans hrhs.symm
  | some at_ =>
    rcases at_ with ⟨a, t⟩
    have h1 : (decPair p : Part ℕ) = Part.some (Nat.pair (encode a) t) := by
      dsimp only [decPair]; rw [hp]; rfl
    have h2 : (decode (α := α × ℕ) p : Part (α × ℕ)) = Part.some (a, t) := by
      rw [hp]; rfl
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
  have hprimArgNat : Nat.RecursiveIn O (fun q ↦ (decArg q : Part ℕ)) :=
    (nat_partrec_ofOption hprimArg).recursiveIn
  have hp_nat : Nat.RecursiveIn O pNat := Nat.RecursiveIn.comp hp hprimArgNat
  have hbool : Primrec boolToNat :=
    Primrec.ite (PrimrecRel.comp Primrec.eq
      (Primrec.comp Primrec.option_getD_default Primrec.decode) (Primrec.const true))
      (Primrec.const 0) (Primrec.const 1)
  have hf : Nat.RecursiveIn O fNat := Nat.RecursiveIn.map_primrec hp_nat (Primrec.nat_iff.1 hbool)
  have hr := Nat.RecursiveIn.rfind hf
  refine (recursiveIn_comp_computableIn (RecursiveIn.iff_nat.mpr hr)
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
    rw [hstep, Part.map_map]
    ext b
    simp only [Part.mem_map_iff, Function.comp_def]
    constructor
    · rintro ⟨x, hx, rfl⟩; cases x <;> simpa using hx
    · intro hb; refine ⟨b, hb, ?_⟩; cases b <;> simp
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
  have hstep : ComputableIn₂ O
      (fun (p : α × List β) (q : ℕ × List γ) ↦ q.2 ++ [f p.1 ((p.2[q.1]?).getD default)]) :=
    Primrec.list_concat.computableIn.comp
      ((ComputableIn.snd.comp ComputableIn.snd).pair
        (hf.comp ((ComputableIn.fst.comp ComputableIn.fst).pair hget.computableIn)))
  refine computableIn_of_eq (ComputableIn.nat_rec
    (Primrec.list_length.comp Primrec.snd).to_comp.computableIn
    (ComputableIn.const []) hstep) fun ⟨a, l⟩ ↦ ?_
  have hrec : ∀ k ≤ l.length,
      Nat.rec (motive := fun _ ↦ List γ) []
        (fun i acc ↦ acc ++ [f a ((l[i]?).getD default)]) k = (l.take k).map (f a) := by
    intro k hk
    induction k with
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
      (computableIn_list_map hpair).comp ((ComputableIn.const ()).pair ComputableIn.id)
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

/-- **Oracle-computable equivalence invariance**: if `π : ℕ ≃ ℕ` has `ComputableIn {seqOracle O} π`
and `ComputableIn {seqOracle O} π.symm`, then `IsKLRandomIn O (X ∘ π)` implies
`IsKLRandomIn O X`. -/
theorem IsKLRandomIn.comp_equiv {O X : ℕ → Bool} (π : ℕ ≃ ℕ)
    (hπ : ComputableIn {seqOracle O} π) (hπsymm : ComputableIn {seqOracle O} π.symm)
    (hX : IsKLRandomIn O (X ∘ π)) : IsKLRandomIn O X := by
  rintro ⟨B, hB, hS⟩
  refine isKLRandomIn_iff.mp hX ⟨pullbackStrategy π B,
    isKLBetStrategyIn_pullbackStrategy π hπ hπsymm hB, fun M ↦ ?_⟩
  obtain ⟨k, h, c, hk, hlt⟩ := hS M
  exact ⟨k, mapHist π.symm h, c, mem_klPlay_pullbackStrategy π B X k hk, hlt⟩

/-- **Oracle-computable equivalence characterization**: if `π : ℕ ≃ ℕ` is `O`-computable in both
directions, then `IsKLRandomIn O (X ∘ π) ↔ IsKLRandomIn O X`. -/
theorem isKLRandomIn_comp_equiv_iff {O X : ℕ → Bool} (π : ℕ ≃ ℕ)
    (hπ : ComputableIn {seqOracle O} π) (hπsymm : ComputableIn {seqOracle O} π.symm) :
    IsKLRandomIn O (X ∘ π) ↔ IsKLRandomIn O X :=
  ⟨IsKLRandomIn.comp_equiv π hπ hπsymm, fun hX ↦
    IsKLRandomIn.comp_equiv π.symm hπsymm hπ (by convert hX using 1; ext n; simp)⟩

/-- **Oracle-computable bijection invariance**: if `π : ℕ → ℕ` is bijective and
`ComputableIn {seqOracle O} π`, then `IsKLRandomIn O (X ∘ π) ↔ IsKLRandomIn O X`. -/
theorem IsKLRandomIn.comp_bijective {O X : ℕ → Bool} {π : ℕ → ℕ}
    (hπ : ComputableIn {seqOracle O} π) (hbij : Function.Bijective π) :
    IsKLRandomIn O (X ∘ π) ↔ IsKLRandomIn O X := by
  let e : ℕ ≃ ℕ := Equiv.ofBijective π hbij
  have he : ComputableIn {seqOracle O} e := computableIn_of_eq hπ fun _ ↦ rfl
  have hp : RecursiveIn₂ {seqOracle O} (fun y x : ℕ ↦ (decide (e x = y) : Part Bool)) :=
    (PrimrecRel.decide Primrec.eq).to_comp.computableIn.comp
      ((he.comp ComputableIn.snd).pair ComputableIn.fst)
  have hsymm : ComputableIn {seqOracle O} e.symm := by
    refine RecursiveIn.of_eq_tot (recursiveIn_rfind hp) fun y ↦ ?_
    have hr := @Nat.mem_rfind (fun x ↦ (decide (e x = y) : Part Bool)) (e.symm y)
    rw [hr]
    refine ⟨by simp [e.apply_symm_apply], fun {m} (hm : m < e.symm y) ↦ ?_⟩
    exact Part.mem_some_iff.mpr <| (decide_eq_false_iff_not.mpr fun (hmy : e m = y) ↦
      hm.ne (e.injective (hmy.trans (e.apply_symm_apply y).symm))).symm
  exact isKLRandomIn_comp_equiv_iff e he hsymm

private def unshiftHist : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => []
  | (n, b) :: tl => if n = 0 then unshiftHist tl else (n - 1, b) :: unshiftHist tl

private lemma primrec_unshiftHist : Primrec unshiftHist := by
  have hhd : Primrec (fun p : List (ℕ × Bool) × ((ℕ × Bool) ×
      (List (ℕ × Bool) × List (ℕ × Bool))) ↦ p.2.1) := Primrec.fst.comp Primrec.snd
  have hacc : Primrec (fun p : List (ℕ × Bool) × ((ℕ × Bool) ×
      (List (ℕ × Bool) × List (ℕ × Bool))) ↦ p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hstep : Primrec (fun p : List (ℕ × Bool) × ((ℕ × Bool) ×
      (List (ℕ × Bool) × List (ℕ × Bool))) ↦
      if p.2.1.1 = 0 then p.2.2.2 else (p.2.1.1 - 1, p.2.1.2) :: p.2.2.2) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp hhd) (Primrec.const 0)) hacc
      (Primrec.list_cons.comp
        ((Primrec.nat_sub.comp (Primrec.fst.comp hhd) (Primrec.const 1)).pair
          (Primrec.snd.comp hhd))
        hacc)
  refine (Primrec.list_rec Primrec.id (Primrec.const []) hstep.to₂).of_eq fun h ↦ ?_
  induction h with
  | nil => rfl
  | cons hd tl ih => rcases hd with ⟨n, b⟩; dsimp only [unshiftHist, id] at ih ⊢; rw [ih]

private lemma mem_unshiftHist_of_mem {h : List (ℕ × Bool)} {n : ℕ} {b : Bool}
    (hmem : (n + 1, b) ∈ h) : (n, b) ∈ unshiftHist h := by
  induction h with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    rcases List.mem_cons.mp hmem with hEq | htl
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; simp [unshiftHist]
    · dsimp only [unshiftHist]; split_ifs <;> [exact ih htl; exact List.mem_cons_of_mem _ (ih htl)]

private lemma mem_fst_of_mem_fst_unshiftHist {h : List (ℕ × Bool)} {k : ℕ}
    (hk : k ∈ (unshiftHist h).map Prod.fst) : k + 1 ∈ h.map Prod.fst := by
  induction h with
  | nil => simp [unshiftHist] at hk
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    dsimp only [unshiftHist] at hk
    split_ifs at hk with hm
    · exact List.mem_cons_of_mem _ (ih hk)
    · rw [List.map_cons, List.mem_cons] at hk ⊢
      rcases hk with rfl | htl
      · exact Or.inl (by omega)
      · exact Or.inr (ih htl)

private lemma isScanHistory_unshiftHist {h : List (ℕ × Bool)} (hh : IsScanHistory h) :
    IsScanHistory (unshiftHist h) := by
  rw [isScanHistory_iff] at hh ⊢
  induction h with
  | nil => simp [unshiftHist]
  | cons hd tl ih =>
    rcases hd with ⟨n, b⟩
    rw [List.map_cons, List.nodup_cons] at hh
    dsimp only [unshiftHist]
    split_ifs with hn
    · exact ih hh.2
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem ↦ hh.1 ?_, ih hh.2⟩
      have hEq : n - 1 + 1 = n := by omega
      exact hEq ▸ mem_fst_of_mem_fst_unshiftHist hmem

private lemma unshiftHist_mapHist_succ (h : List (ℕ × Bool)) :
    unshiftHist (mapHist (· + 1) h) = h := by
  induction h with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨n, b⟩
    change unshiftHist ((n + 1, b) :: mapHist (· + 1) tl) = (n, b) :: tl
    dsimp only [unshiftHist]; simp [ih]

private def shiftUpStrategy (B : List (ℕ × Bool) →. (ℕ × ℚ)) :
    List (ℕ × Bool) →. (ℕ × ℚ) :=
  fun h ↦ (B (unshiftHist h)).map fun nq ↦ (nq.1 + 1, nq.2)

private lemma isKLBetStrategyIn_shiftUpStrategy {O : ℕ → Bool}
    {B : List (ℕ × Bool) →. (ℕ × ℚ)} (hB : IsKLBetStrategyIn O B) :
    IsKLBetStrategyIn O (shiftUpStrategy B) := by
  refine isKLBetStrategyIn_iff.mpr ⟨?_, fun h m q hh hm ↦ ?_⟩
  · have hpost : ComputableIn₂ {seqOracle O}
        (fun (_ : List (ℕ × Bool)) (nq : ℕ × ℚ) ↦ (nq.1 + 1, nq.2)) :=
      ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair
        (Primrec.snd.comp Primrec.snd)).to_comp.computableIn
    exact recursiveIn_map
      (recursiveIn_comp_computableIn hB.recursiveIn primrec_unshiftHist.to_comp.computableIn)
      hpost
  · simp only [shiftUpStrategy, Part.mem_map_iff, Prod.exists, Prod.mk.injEq] at hm
    rcases hm with ⟨n, q', hnq', rfl, rfl⟩
    obtain ⟨hn, hq⟩ :=
      (isKLBetStrategyIn_iff.mp hB).2 (unshiftHist h) n q' (isScanHistory_unshiftHist hh) hnq'
    refine ⟨fun hmem ↦ hn ?_, hq⟩
    rw [List.mem_map] at hmem ⊢
    rcases hmem with ⟨⟨m, b⟩, hmb, rfl⟩
    exact ⟨(n, b), mem_unshiftHist_of_mem hmb, rfl⟩

private lemma mem_klPlay_shiftUpStrategy (B : List (ℕ × Bool) →. (ℕ × ℚ)) (X : ℕ → Bool)
    (k : ℕ) {h : List (ℕ × Bool)} {c : ℚ} (hk : (h, c) ∈ klPlay B (fun n ↦ X (n + 1)) k) :
    (mapHist (· + 1) h, c) ∈ klPlay (shiftUpStrategy B) X k := by
  induction k generalizing h c with
  | zero =>
    rw [klPlay_zero, Part.mem_some_iff, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    rw [klPlay_zero, Part.mem_some_iff, mapHist_nil]
  | succ k ih =>
    obtain ⟨h₀, c₀, n, q, hk₀, hnq, rfl, rfl⟩ := mem_klPlay_succ_iff.mp hk
    have hB' : (n + 1, q) ∈ shiftUpStrategy B (mapHist (· + 1) h₀) := by
      simp only [shiftUpStrategy, unshiftHist_mapHist_succ, Part.mem_map_iff, Prod.exists,
        Prod.mk.injEq]
      exact ⟨n, q, hnq, rfl, rfl⟩
    rw [mem_klPlay_succ_iff]
    exact ⟨mapHist (· + 1) h₀, c₀, n + 1, q, ih hk₀, hB', by simp, rfl⟩

/-- **Left-shift invariance**: if `X : ℕ → Bool` is `O`-Kolmogorov–Loveland random, then its
shifted tail `fun n ↦ X (n + 1)` is also `O`-Kolmogorov–Loveland random. -/
theorem IsKLRandomIn.shift {O X : ℕ → Bool} (hX : IsKLRandomIn O X) :
    IsKLRandomIn O (fun n ↦ X (n + 1)) := by
  rintro ⟨B, hB, hS⟩
  refine isKLRandomIn_iff.mp hX ⟨shiftUpStrategy B, isKLBetStrategyIn_shiftUpStrategy hB,
    fun M ↦ ?_⟩
  obtain ⟨k, h, c, hk, hlt⟩ := hS M
  exact ⟨k, mapHist (· + 1) h, c, mem_klPlay_shiftUpStrategy B X k hk, hlt⟩

end BijectionAndShiftInvariance

section OpenConjectures

/-- **Open Question (van Lambalgen's Theorem for Kolmogorov–Loveland Randomness)**: whether two
binary sequences `A, B : ℕ → Bool` have a Kolmogorov–Loveland random parity join `joinSeq A B` if
and only if `A` is Kolmogorov–Loveland random and `B` is `A`-Kolmogorov–Loveland random.

Literature: W. Merkle, J. S. Miller, A. Nies, J. Reimann, and F. Stephan, "Kolmogorov–Loveland
randomness and stochasticity", *Annals of Pure and Applied Logic* 138(1–3):183–210 (2006),
Question 12; D. Diamondstone, N. Greenberg, and D. Turetsky, "A van Lambalgen theorem for Demuth
randomness", *Proceedings of the 12th Asian Logic Colloquium*, pp. 115–124, World Scientific
(2013). -/
@[expose] def KolmogorovLovelandVanLambalgenConjecture : Prop :=
  ∀ A B : ℕ → Bool, IsKLRandom (joinSeq A B) ↔ IsKLRandom A ∧ IsKLRandomIn A B

/-- Definitional unfolding of `PaperLib.Computability.KolmogorovLovelandVanLambalgenConjecture`. -/
lemma kolmogorovLovelandVanLambalgenConjecture_def :
    KolmogorovLovelandVanLambalgenConjecture =
      (∀ A B : ℕ → Bool, IsKLRandom (joinSeq A B) ↔ IsKLRandom A ∧ IsKLRandomIn A B) := rfl

/-- Logical characterization of `PaperLib.Computability.KolmogorovLovelandVanLambalgenConjecture`.
-/
@[grind =] lemma kolmogorovLovelandVanLambalgenConjecture_iff :
    KolmogorovLovelandVanLambalgenConjecture ↔
      ∀ A B : ℕ → Bool, IsKLRandom (joinSeq A B) ↔ IsKLRandom A ∧ IsKLRandomIn A B := Iff.rfl

end OpenConjectures

end PaperLib.Computability
