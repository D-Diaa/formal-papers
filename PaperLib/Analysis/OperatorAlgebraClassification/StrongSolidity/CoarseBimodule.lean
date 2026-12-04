/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.FreeTree
public import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.TracialExpectation
public import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.TensorSpace
public import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.FreeHaagerup

/-!
# Free Product Embedding $L(F_\alpha) \subset L(F_\alpha * F_\beta)$

Under standard Lean axioms, we embed $F_\alpha = \mathrm{FreeGroup}\;\alpha$ as the left free
factor inside $\widetilde{G} = F_\alpha * F_\beta = \mathrm{FreeGroup}(\alpha \oplus \beta)$, and
construct:
- The right-coset decomposition `eCoset` ($F_\alpha \times \mathrm{CosetRep} \simeq \widetilde{G}$)
  and amplified embedding `embLOp` of $\mathcal{B}(\ell^2(F_\alpha))$ into
  $\mathcal{B}(\ell^2(\widetilde{G}))$;
- The conditional expectation `condExpToM` from $L(\widetilde{G})$ to $L(F_\alpha)$ and the
  right-multiplication norm identity `exists_sqrt_rightMulOp_embLIso_eq`:
  $\|R_x(\iota \xi)\| = \|R_s \xi\|$ where $s = \sqrt{\mathrm{condExpToM}(x x^*)}$;
- The middle-word decomposition `eMid` ($F_\alpha \times (\mathrm{MidWord} \times F_\alpha)
  \simeq \widetilde{G} \setminus \iota_L(F_\alpha)$) inducing the coarse-bimodule co-isometry
  `coarseProj`, satisfying `coarseProj^* ∘ coarseProj = 1 - embLProj` and left/right
  $L(F_\alpha)$-equivariance.

## Main definitions
* `PaperLib.VonNeumannAlgebra.{Gtilde, Htilde, embL, embR, retrL, retrR, CosetRep, eCoset}`
* `PaperLib.VonNeumannAlgebra.{MidWord, eMid, UCoset, embLOp, embLIso, Msub, embLM, embLProj}`
* `PaperLib.VonNeumannAlgebra.{condExpToM, CoarseAnc, Hcoarse, eSplit, coarseIso, coarseProj}`
* `PaperLib.VonNeumannAlgebra.coarseRightOp`

## Main results
* `PaperLib.VonNeumannAlgebra.{embL_injective, embR_injective, embLIso_adjoint_comp_self}`
* `PaperLib.VonNeumannAlgebra.{embLProj_eq_subL2Proj, exists_sqrt_rightMulOp_embLIso_eq}`
* `PaperLib.VonNeumannAlgebra.{coarseProj_adjoint_comp_self, coarseProj_comp_embLOp}`
* `PaperLib.VonNeumannAlgebra.coarseProj_comp_rightMulOp_embLM`

## References
* S. Popa, *Strong rigidity of $\mathrm{II}_1$ factors arising from malleable actions of
  $w$-rigid groups, I*, Invent. Math. **165** (2006), 369--408, DOI `10.1007/s00222-006-0501-4`.
* N. Ozawa and S. Popa, *On a class of $\mathrm{II}_1$ factors with at most one Cartan
  subalgebra*, Ann. of Math. **172** (2010), 713--749, DOI `10.4007/annals.2010.172.713`.
* N. P. Brown and N. Ozawa, *$C^*$-Algebras and Finite-Dimensional Approximations*,
  Grad. Stud. Math. **88**, AMS, 2008, DOI `10.1090/gsm/088`.
* A. M. Sinclair and R. R. Smith, *Finite von Neumann Algebras and Masas*,
  London Math. Soc. Lecture Note Ser. **351**, Cambridge Univ. Press, 2008,
  DOI `10.1017/cbo9780511666230`.
-/

open scoped InnerProductSpace ComplexOrder ENNReal BigOperators

namespace PaperLib.VonNeumannAlgebra

open _root_.VonNeumannAlgebra

public section

section CoarseBimodule

/-- The free product group $\widetilde{G} = F_\alpha * F_\beta =
\mathrm{FreeGroup}(\alpha \oplus \beta)$. -/
abbrev Gtilde (α β : Type*) : Type _ := FreeGroup (α ⊕ β)

/-- The Hilbert space $\ell^2(\widetilde{G})$. -/
abbrev Htilde (α β : Type*) : Type _ := lp (fun _ : Gtilde α β ↦ ℂ) 2

/-- Left free-factor inclusion $\iota_L : F_\alpha \hookrightarrow \widetilde{G}$. -/
@[expose] def embL (α β : Type*) : FreeGroup α →* Gtilde α β := FreeGroup.map Sum.inl

theorem embL_def {α β : Type*} : embL α β = FreeGroup.map Sum.inl := rfl

/-- Right free-factor inclusion $\iota_R : F_\beta \hookrightarrow \widetilde{G}$. -/
@[expose] def embR (α β : Type*) : FreeGroup β →* Gtilde α β := FreeGroup.map Sum.inr

theorem embR_def {α β : Type*} : embR α β = FreeGroup.map Sum.inr := rfl

/-- Left retraction $\widetilde{G} \to F_\alpha$ killing the right free factor. -/
def retrL (α β : Type*) : Gtilde α β →* FreeGroup α :=
  FreeGroup.lift (Sum.elim FreeGroup.of (fun _ ↦ 1))

/-- Right retraction $\widetilde{G} \to F_\beta$ killing the left free factor. -/
def retrR (α β : Type*) : Gtilde α β →* FreeGroup β :=
  FreeGroup.lift (Sum.elim (fun _ ↦ 1) FreeGroup.of)

/-- Left retraction is a left inverse to `embL`. -/
theorem retrL_embL {α β : Type*} (g : FreeGroup α) : retrL α β (embL α β g) = g := by
  induction g using FreeGroup.induction_on with
  | one => simp
  | of a => simp [embL, retrL]
  | inv_of a => simp [embL, retrL]
  | mul x y hx hy => simp [hx, hy]

/-- Right retraction is a left inverse to `embR`. -/
theorem retrR_embR {α β : Type*} (h : FreeGroup β) : retrR α β (embR α β h) = h := by
  induction h using FreeGroup.induction_on with
  | one => simp
  | of b => simp [embR, retrR]
  | inv_of b => simp [embR, retrR]
  | mul x y hx hy => simp [hx, hy]

/-- Injectivity of the left free-factor inclusion `embL`. -/
theorem embL_injective {α β : Type*} : Function.Injective (embL α β) :=
  Function.LeftInverse.injective (retrL_embL (α := α) (β := β))

/-- Injectivity of the right free-factor inclusion `embR`. -/
theorem embR_injective {α β : Type*} : Function.Injective (embR α β) :=
  Function.LeftInverse.injective (retrR_embR (α := α) (β := β))

/-- Lift a word in $F_\alpha$ into the left free factor of $\widetilde{G}$. -/
@[expose] def mapInlWord {α : Type*} (β : Type*) (L : List (α × Bool)) :
    List ((α ⊕ β) × Bool) :=
  L.map fun p ↦ (Sum.inl p.1, p.2)

theorem mapInlWord_def {α β : Type*} (L : List (α × Bool)) :
    mapInlWord β L = L.map fun p ↦ (Sum.inl p.1, p.2) := rfl

/-- Lift a word in $F_\beta$ into the right free factor of $\widetilde{G}$. -/
@[expose] def mapInrWord (α : Type*) {β : Type*} (L : List (β × Bool)) :
    List ((α ⊕ β) × Bool) :=
  L.map fun p ↦ (Sum.inr p.1, p.2)

theorem mapInrWord_def {α β : Type*} (L : List (β × Bool)) :
    mapInrWord α L = L.map fun p ↦ (Sum.inr p.1, p.2) := rfl

/-- `mapInlWord` preserves reducedness of words. -/
theorem isReduced_mapInlWord {α β : Type*} {L : List (α × Bool)} (hL : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (mapInlWord β L) := by
  unfold FreeGroup.IsReduced mapInlWord at *
  rw [List.isChain_map]
  exact hL.imp fun _ _ h heq ↦ h (Sum.inl.inj heq)

/-- `mapInrWord` preserves reducedness of words. -/
theorem isReduced_mapInrWord {α β : Type*} {L : List (β × Bool)} (hL : FreeGroup.IsReduced L) :
    FreeGroup.IsReduced (mapInrWord α L) := by
  unfold FreeGroup.IsReduced mapInrWord at *
  rw [List.isChain_map]
  exact hL.imp fun _ _ h heq ↦ h (Sum.inr.inj heq)

/-- Reduced word of `embL α β g` equals `mapInlWord β g.toWord`. -/
theorem toWord_embL {α β : Type*} [DecidableEq α] [DecidableEq β] (g : FreeGroup α) :
    (embL α β g).toWord = mapInlWord β g.toWord := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := g)]
  rw [embL, FreeGroup.map.mk, FreeGroup.toWord_mk]
  exact (isReduced_mapInlWord FreeGroup.isReduced_toWord).reduce_eq

/-- Reduced word of `embR α β h` equals `mapInrWord α h.toWord`. -/
theorem toWord_embR {α β : Type*} [DecidableEq α] [DecidableEq β] (h : FreeGroup β) :
    (embR α β h).toWord = mapInrWord α h.toWord := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := h)]
  rw [embR, FreeGroup.map.mk, FreeGroup.toWord_mk]
  exact (isReduced_mapInrWord FreeGroup.isReduced_toWord).reduce_eq

/-- `FreeGroup.invRev` commutes with `mapInlWord`. -/
theorem invRev_mapInlWord {α β : Type*} (L : List (α × Bool)) :
    FreeGroup.invRev (mapInlWord β L) = mapInlWord β (FreeGroup.invRev L) := by
  simp [FreeGroup.invRev, mapInlWord, List.map_reverse, Function.comp_def]

/-! ### Right Cosets of $\iota_L(F_\alpha)$ in $\widetilde{G}$ -/

/-- A word in $\widetilde{G}$ does not start with a left-factor letter. -/
@[expose] def startsNotInl {α β : Type*} (L : List ((α ⊕ β) × Bool)) : Prop :=
  match L with
  | (Sum.inl _, _) :: _ => False
  | _ => True

/-- Canonical right-coset representatives of $\iota_L(F_\alpha) \backslash \widetilde{G}$:
reduced words not beginning with a `Sum.inl` letter. -/
abbrev CosetRep (α β : Type*) [DecidableEq α] [DecidableEq β] : Type _ :=
  {r : Gtilde α β // startsNotInl r.toWord}

/-- The trivial coset representative $1 \in \mathrm{CosetRep}\;\alpha\;\beta$. -/
def cosetOne (α β : Type*) [DecidableEq α] [DecidableEq β] : CosetRep α β :=
  ⟨1, by simp [startsNotInl, FreeGroup.toWord_one]⟩

theorem cosetOne_coe {α β : Type*} [DecidableEq α] [DecidableEq β] :
    (cosetOne α β).1 = 1 := by rfl

/-- Concatenating a reduced left-factor word with a reduced `startsNotInl` word stays reduced. -/
theorem isReduced_mapInlWord_append {α β : Type*} {l : List (α × Bool)}
    {r : List ((α ⊕ β) × Bool)}
    (hl : FreeGroup.IsReduced l) (hr : FreeGroup.IsReduced r) (hnot : startsNotInl r) :
    FreeGroup.IsReduced (mapInlWord β l ++ r) := by
  unfold FreeGroup.IsReduced
  rw [List.isChain_append]
  refine ⟨isReduced_mapInlWord hl, hr, ?_⟩
  intro a ha b hb heq
  have ha_mem : a ∈ mapInlWord β l := List.mem_of_getLast? ha
  rcases List.mem_map.mp ha_mem with ⟨p, _, rfl⟩
  cases r with
  | nil => simp at hb
  | cons hd tl =>
      simp only [List.head?_cons, Option.mem_some_iff] at hb
      subst hb
      rcases hd with ⟨x | y, s⟩
      · exact False.elim hnot
      · simp at heq

/-- Reduced word of `embL α β g * r.1` is `mapInlWord β g.toWord ++ r.1.toWord`. -/
theorem toWord_embL_mul_cosetRep {α β : Type*} [DecidableEq α] [DecidableEq β]
    (g : FreeGroup α) (r : CosetRep α β) :
    (embL α β g * r.1).toWord = mapInlWord β g.toWord ++ r.1.toWord := by
  rw [FreeGroup.toWord_mul, toWord_embL]
  exact (isReduced_mapInlWord_append FreeGroup.isReduced_toWord
    FreeGroup.isReduced_toWord r.2).reduce_eq

/-- Split off the maximal leading prefix of left-factor (`Sum.inl`) letters from a word. -/
def splitLeftPrefix {α β : Type*} :
    List ((α ⊕ β) × Bool) → List (α × Bool) × List ((α ⊕ β) × Bool)
  | [] => ([], [])
  | (Sum.inl a, s) :: rest =>
      let p := splitLeftPrefix rest
      ((a, s) :: p.1, p.2)
  | (Sum.inr b, s) :: rest => ([], (Sum.inr b, s) :: rest)

/-- Reassembling the output of `splitLeftPrefix` recovers the original word. -/
theorem splitLeftPrefix_reassemble {α β : Type*} (L : List ((α ⊕ β) × Bool)) :
    mapInlWord β (splitLeftPrefix L).1 ++ (splitLeftPrefix L).2 = L := by
  induction L with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨a | b, s⟩
      · change (Sum.inl a, s) ::
            (mapInlWord β (splitLeftPrefix tl).1 ++ (splitLeftPrefix tl).2) = _
        rw [ih]
      · rfl

/-- The suffix returned by `splitLeftPrefix` satisfies `startsNotInl`. -/
theorem splitLeftPrefix_snd_startsNotInl {α β : Type*} (L : List ((α ⊕ β) × Bool)) :
    startsNotInl (splitLeftPrefix L).2 := by
  induction L with
  | nil => trivial
  | cons hd tl ih =>
      rcases hd with ⟨a | b, s⟩
      · exact ih
      · trivial

/-- `splitLeftPrefix` recovers `(l, r)` from `mapInlWord β l ++ r` when `startsNotInl r`. -/
theorem splitLeftPrefix_mapInlWord_append {α β : Type*} (l : List (α × Bool))
    {r : List ((α ⊕ β) × Bool)} (hr : startsNotInl r) :
    splitLeftPrefix (mapInlWord β l ++ r) = (l, r) := by
  induction l with
  | nil =>
      cases r with
      | nil => rfl
      | cons hd tl =>
          rcases hd with ⟨a | b, s⟩
          · exact False.elim hr
          · rfl
  | cons hd tl ih =>
      rcases hd with ⟨a, s⟩
      change ((a, s) :: (splitLeftPrefix (mapInlWord β tl ++ r)).1,
        (splitLeftPrefix (mapInlWord β tl ++ r)).2) = ((a, s) :: tl, r)
      rw [ih]

/-- The left prefix returned by `splitLeftPrefix` on a reduced word is reduced. -/
theorem splitLeftPrefix_fst_isReduced {α β : Type*} {L : List ((α ⊕ β) × Bool)}
    (hL : FreeGroup.IsReduced L) : FreeGroup.IsReduced (splitLeftPrefix L).1 := by
  have hpref : mapInlWord β (splitLeftPrefix L).1 <:+: L :=
    ⟨[], (splitLeftPrefix L).2, by simpa using splitLeftPrefix_reassemble L⟩
  have hmap : FreeGroup.IsReduced (mapInlWord β (splitLeftPrefix L).1) := hL.infix hpref
  unfold FreeGroup.IsReduced mapInlWord at hmap
  rw [List.isChain_map] at hmap
  exact hmap.imp fun _ _ h heq ↦ h (congrArg Sum.inl heq)

/-- The suffix returned by `splitLeftPrefix` on a reduced word is reduced. -/
theorem splitLeftPrefix_snd_isReduced {α β : Type*} {L : List ((α ⊕ β) × Bool)}
    (hL : FreeGroup.IsReduced L) : FreeGroup.IsReduced (splitLeftPrefix L).2 :=
  hL.infix ⟨mapInlWord β (splitLeftPrefix L).1, [], by
    simpa using splitLeftPrefix_reassemble L⟩

/-- Explicit coset bijection $F_\alpha \times \mathrm{CosetRep}\;\alpha\;\beta \simeq \widetilde{G}$
sending $(g, r) \mapsto \iota_L(g) r$. -/
def eCoset (α β : Type*) [DecidableEq α] [DecidableEq β] :
    FreeGroup α × CosetRep α β ≃ Gtilde α β where
  toFun p := embL α β p.1 * p.2.1
  invFun w :=
    let p := splitLeftPrefix w.toWord
    (FreeGroup.mk p.1,
      ⟨FreeGroup.mk p.2, by
        rw [FreeGroup.toWord_mk,
          (splitLeftPrefix_snd_isReduced FreeGroup.isReduced_toWord).reduce_eq]
        exact splitLeftPrefix_snd_startsNotInl w.toWord⟩)
  left_inv p := by
    rcases p with ⟨g, r⟩
    have hsplit : splitLeftPrefix (embL α β g * r.1).toWord = (g.toWord, r.1.toWord) := by
      rw [toWord_embL_mul_cosetRep]
      exact splitLeftPrefix_mapInlWord_append g.toWord r.2
    ext1
    · dsimp; rw [hsplit]; exact FreeGroup.mk_toWord
    · apply Subtype.ext; dsimp; rw [hsplit]; exact FreeGroup.mk_toWord
  right_inv w := by
    apply FreeGroup.toWord_injective; dsimp
    have hr1 : FreeGroup.IsReduced (splitLeftPrefix w.toWord).1 :=
      splitLeftPrefix_fst_isReduced FreeGroup.isReduced_toWord
    have hr2 : FreeGroup.IsReduced (splitLeftPrefix w.toWord).2 :=
      splitLeftPrefix_snd_isReduced FreeGroup.isReduced_toWord
    let r : CosetRep α β :=
      ⟨FreeGroup.mk (splitLeftPrefix w.toWord).2, by
        rw [FreeGroup.toWord_mk, hr2.reduce_eq]
        exact splitLeftPrefix_snd_startsNotInl w.toWord⟩
    change (embL α β (FreeGroup.mk (splitLeftPrefix w.toWord).1) * r.1).toWord = w.toWord
    rw [toWord_embL_mul_cosetRep, FreeGroup.toWord_mk, hr1.reduce_eq]
    change mapInlWord β (splitLeftPrefix w.toWord).1 ++
      (FreeGroup.mk (splitLeftPrefix w.toWord).2).toWord = w.toWord
    rw [FreeGroup.toWord_mk, hr2.reduce_eq]
    exact splitLeftPrefix_reassemble w.toWord

@[simp] theorem eCoset_apply {α β : Type*} [DecidableEq α] [DecidableEq β]
    (g : FreeGroup α) (r : CosetRep α β) :
    eCoset α β (g, r) = embL α β g * r.1 := by rfl

/-- `eCoset.symm` sends `embL α β g` to `(g, cosetOne α β)`. -/
theorem eCoset_symm_embL {α β : Type*} [DecidableEq α] [DecidableEq β] (g : FreeGroup α) :
    (eCoset α β).symm (embL α β g) = (g, cosetOne α β) := by
  apply (eCoset α β).injective
  simp [cosetOne_coe]

/-- Membership in `Set.range (embL α β)` holds iff the coset representative is `cosetOne α β`. -/
theorem mem_range_embL_iff_coset_eq_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    (w : Gtilde α β) :
    w ∈ Set.range (embL α β) ↔ ((eCoset α β).symm w).2 = cosetOne α β := by
  constructor
  · rintro ⟨g, rfl⟩; rw [eCoset_symm_embL]
  · intro h
    refine ⟨((eCoset α β).symm w).1, ?_⟩
    have hw := (eCoset α β).apply_symm_apply w
    rw [eCoset_apply, h, cosetOne_coe, mul_one] at hw; exact hw

/-! ### Middle-Word Decomposition of $\widetilde{G} \setminus \iota_L(F_\alpha)$ -/

/-- A nontrivial element of $\widetilde{G}$ whose reduced word both begins and ends with a
right-factor (`Sum.inr`) letter. -/
@[expose] def isMidWord {α β : Type*} [DecidableEq α] [DecidableEq β]
    (m : Gtilde α β) : Prop :=
  m ≠ 1 ∧ startsNotInl m.toWord ∧ startsNotInl m⁻¹.toWord

/-- Type of middle words $m \in \widetilde{G}$ starting and ending with `Sum.inr` letters. -/
abbrev MidWord (α β : Type*) [DecidableEq α] [DecidableEq β] : Type _ :=
  {m : Gtilde α β // isMidWord m}

/-- Inversion preserves `MidWord`. -/
def midWordInv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (m : MidWord α β) : MidWord α β :=
  ⟨m.1⁻¹, ⟨inv_ne_one.mpr m.2.1, m.2.2.2, by simpa using m.2.2.1⟩⟩

@[simp] theorem midWordInv_val {α β : Type*} [DecidableEq α] [DecidableEq β]
    (m : MidWord α β) : (midWordInv m).1 = m.1⁻¹ := by rfl

@[simp] theorem midWordInv_invol {α β : Type*} [DecidableEq α] [DecidableEq β]
    (m : MidWord α β) : midWordInv (midWordInv m) = m := by
  apply Subtype.ext; simp

section MidWordAndCoset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Reduced word of `m.1 * embL α β gR` for `m : MidWord α β`. -/
theorem toWord_midWord_mul_embL (m : MidWord α β) (gR : FreeGroup α) :
    (m.1 * embL α β gR).toWord = m.1.toWord ++ mapInlWord β gR.toWord := by
  have hinv : ((m.1 * embL α β gR)⁻¹).toWord = mapInlWord β (gR⁻¹).toWord ++ m.1⁻¹.toWord := by
    rw [mul_inv_rev, ← map_inv]
    exact toWord_embL_mul_cosetRep gR⁻¹ ⟨m.1⁻¹, m.2.2.2⟩
  have h1 : (m.1 * embL α β gR).toWord = FreeGroup.invRev ((m.1 * embL α β gR)⁻¹).toWord := by
    rw [FreeGroup.toWord_inv, FreeGroup.invRev_invRev]
  rw [h1, hinv, FreeGroup.invRev_append, invRev_mapInlWord, ← FreeGroup.toWord_inv,
    ← FreeGroup.toWord_inv, inv_inv, inv_inv]

/-- Right-multiplying a `MidWord` by `embL α β gR` preserves `startsNotInl`. -/
theorem midWord_mul_embL_startsNotInl (m : MidWord α β) (gR : FreeGroup α) :
    startsNotInl (m.1 * embL α β gR).toWord := by
  rw [toWord_midWord_mul_embL]
  have hne : m.1.toWord ≠ [] := fun h ↦ m.2.1 (FreeGroup.toWord_eq_nil_iff.mp h)
  cases h : m.1.toWord with
  | nil => exact absurd h hne
  | cons hd tl =>
      have hm := m.2.2.1; rw [h] at hm
      rcases hd with ⟨a | b, s⟩
      · exact False.elim hm
      · simp [startsNotInl]

/-- Right-multiplying a `MidWord` by `embL α β gR` never produces `1`. -/
theorem midWord_mul_embL_ne_one (m : MidWord α β) (gR : FreeGroup α) :
    m.1 * embL α β gR ≠ 1 := by
  intro h
  have hw := congrArg FreeGroup.toWord h
  rw [toWord_midWord_mul_embL, FreeGroup.toWord_one, List.append_eq_nil_iff] at hw
  exact m.2.1 (FreeGroup.toWord_eq_nil_iff.mp hw.1)

end MidWordAndCoset

/-- Canonical bijection $F_\alpha \times (\mathrm{MidWord}\;\alpha\;\beta \times F_\alpha) \simeq
\widetilde{G} \setminus \iota_L(F_\alpha)$ sending $(g_L, (m, g_R)) \mapsto
\iota_L(g_L) m \iota_L(g_R)$. -/
def eMid (α β : Type*) [DecidableEq α] [DecidableEq β] :
    FreeGroup α × (MidWord α β × FreeGroup α) ≃
      {w : Gtilde α β // w ∉ Set.range (embL α β)} where
  toFun p :=
    ⟨embL α β p.1 * p.2.1.1 * embL α β p.2.2, by
      rw [mul_assoc, mem_range_embL_iff_coset_eq_one]
      let r : CosetRep α β :=
        ⟨p.2.1.1 * embL α β p.2.2, midWord_mul_embL_startsNotInl p.2.1 p.2.2⟩
      change ((eCoset α β).symm (eCoset α β (p.1, r))).2 ≠ cosetOne α β
      rw [(eCoset α β).symm_apply_apply]
      intro h; exact midWord_mul_embL_ne_one p.2.1 p.2.2 (congrArg Subtype.val h)⟩
  invFun w :=
    let p₁ := (eCoset α β).symm w.1
    let p₂ := (eCoset α β).symm p₁.2.1⁻¹
    have hr_ne : p₁.2.1 ≠ 1 :=
      fun h ↦ w.2 ((mem_range_embL_iff_coset_eq_one w.1).mpr (Subtype.ext h))
    have hm'_ne : p₂.2.1 ≠ 1 := by
      intro h
      have hw2 : p₁.2.1⁻¹ = embL α β p₂.1 := by
        have h' := (eCoset α β).apply_symm_apply p₁.2.1⁻¹
        rw [eCoset_apply, h, mul_one] at h'
        exact h'.symm
      have hr_eq : p₁.2.1 = embL α β p₂.1⁻¹ := by rw [← inv_inv p₁.2.1, hw2, map_inv]
      have h1 := (mem_range_embL_iff_coset_eq_one p₁.2.1).mp ⟨p₂.1⁻¹, hr_eq.symm⟩
      have hcos : (eCoset α β).symm p₁.2.1 = (1, p₁.2) := by
        apply (eCoset α β).injective; simp [eCoset_apply]
      rw [hcos] at h1; exact hr_ne (congrArg Subtype.val h1)
    have hstart_inv : startsNotInl (p₂.2.1⁻¹).toWord := by
      have hinv_w : p₁.2.1⁻¹.toWord = mapInlWord β p₂.1.toWord ++ p₂.2.1.toWord := by
        rw [← toWord_embL_mul_cosetRep p₂.1 p₂.2, ← eCoset_apply,
          (eCoset α β).apply_symm_apply]
      have hr_w : p₁.2.1.toWord = (p₂.2.1⁻¹).toWord ++ mapInlWord β (p₂.1⁻¹).toWord := by
        have h1 : p₁.2.1.toWord = FreeGroup.invRev p₁.2.1⁻¹.toWord := by
          rw [FreeGroup.toWord_inv, FreeGroup.invRev_invRev]
        rw [h1, hinv_w, FreeGroup.invRev_append, invRev_mapInlWord,
          ← FreeGroup.toWord_inv, ← FreeGroup.toWord_inv]
      have hne_list : (p₂.2.1⁻¹).toWord ≠ [] :=
        fun h ↦ inv_ne_one.mpr hm'_ne (FreeGroup.toWord_eq_nil_iff.mp h)
      cases h : (p₂.2.1⁻¹).toWord with
      | nil => exact absurd h hne_list
      | cons hd tl =>
          have hst := p₁.2.2; rw [hr_w, h, List.cons_append] at hst
          rcases hd with ⟨a | b, s⟩
          · exact False.elim hst
          · trivial
    (p₁.1, (⟨p₂.2.1⁻¹, ⟨inv_ne_one.mpr hm'_ne, hstart_inv, by simpa using p₂.2.2⟩⟩, p₂.1⁻¹))
  left_inv p := by
    rcases p with ⟨gL, m, gR⟩
    let r : CosetRep α β := ⟨m.1 * embL α β gR, midWord_mul_embL_startsNotInl m gR⟩
    have h1 : (eCoset α β).symm (embL α β gL * m.1 * embL α β gR) = (gL, r) := by
      rw [mul_assoc]; exact (eCoset α β).symm_apply_apply (gL, r)
    have h2 : (eCoset α β).symm r.1⁻¹ = (gR⁻¹, ⟨m.1⁻¹, m.2.2.2⟩) := by
      have hr_inv : r.1⁻¹ = embL α β gR⁻¹ * m.1⁻¹ := by
        change (m.1 * embL α β gR)⁻¹ = _; rw [mul_inv_rev, map_inv]
      rw [hr_inv]; exact (eCoset α β).symm_apply_apply (gR⁻¹, ⟨m.1⁻¹, m.2.2.2⟩)
    ext1
    · dsimp; rw [h1]
    · ext1
      · apply Subtype.ext; dsimp; rw [h1, h2]; simp
      · dsimp; rw [h1, h2]; simp
  right_inv w := by
    apply Subtype.ext; dsimp
    have h1 : embL α β ((eCoset α β).symm w.1).1 * ((eCoset α β).symm w.1).2.1 = w.1 :=
      (eCoset α β).apply_symm_apply w.1
    have h2 : embL α β ((eCoset α β).symm ((eCoset α β).symm w.1).2.1⁻¹).1 *
        ((eCoset α β).symm ((eCoset α β).symm w.1).2.1⁻¹).2.1 =
        ((eCoset α β).symm w.1).2.1⁻¹ := (eCoset α β).apply_symm_apply _
    have h3 : ((eCoset α β).symm ((eCoset α β).symm w.1).2.1⁻¹).2.1⁻¹ *
        embL α β ((eCoset α β).symm ((eCoset α β).symm w.1).2.1⁻¹).1⁻¹ =
        ((eCoset α β).symm w.1).2.1 := by
      simpa [mul_inv_rev, map_inv] using congrArg Inv.inv h2
    rw [mul_assoc, h3, h1]

@[simp] theorem eMid_val {α β : Type*} [DecidableEq α] [DecidableEq β]
    (gL : FreeGroup α) (m : MidWord α β) (gR : FreeGroup α) :
    (eMid α β (gL, (m, gR))).1 = embL α β gL * m.1 * embL α β gR := by rfl

/-- The complement of `Set.range (embL α β)` is closed under inversion. -/
theorem inv_not_mem_range_embL {α β : Type*} {w : Gtilde α β}
    (hw : w ∉ Set.range (embL α β)) :
    w⁻¹ ∉ Set.range (embL α β) := by
  rintro ⟨g, hg⟩; exact hw ⟨g⁻¹, by rw [map_inv, hg, inv_inv]⟩

/-- Action of `eMid.symm` under group inversion. -/
theorem eMid_symm_inv {α β : Type*} [DecidableEq α] [DecidableEq β]
    {w : Gtilde α β} (hw : w ∉ Set.range (embL α β)) :
    (eMid α β).symm ⟨w⁻¹, inv_not_mem_range_embL hw⟩ =
      (((eMid α β).symm ⟨w, hw⟩).2.2⁻¹,
        (midWordInv ((eMid α β).symm ⟨w, hw⟩).2.1, ((eMid α β).symm ⟨w, hw⟩).1⁻¹)) := by
  apply (eMid α β).injective; apply Subtype.ext
  rw [(eMid α β).apply_symm_apply, eMid_val, midWordInv_val]
  have hval : embL α β ((eMid α β).symm ⟨w, hw⟩).1 * ((eMid α β).symm ⟨w, hw⟩).2.1.1 *
      embL α β ((eMid α β).symm ⟨w, hw⟩).2.2 = w :=
    congrArg Subtype.val ((eMid α β).apply_symm_apply ⟨w, hw⟩)
  change w⁻¹ = _; conv_lhs => rw [← hval]
  simp [mul_inv_rev, map_inv, mul_assoc]

/-! ### Left-Factor Embedding `embLOp` and `embLIso` -/

/-- Unitary identification $\ell^2(F_\alpha \times \mathrm{CosetRep}\;\alpha\;\beta) \simeq
\ell^2(\widetilde{G})$. -/
noncomputable def UCoset (α β : Type*) [DecidableEq α] [DecidableEq β] :
    lp (fun _ : FreeGroup α × CosetRep α β ↦ ℂ) 2 ≃ₗᵢ[ℂ] Htilde α β :=
  lpCongrEquiv (eCoset α β)

/-- Amplified embedding of $\mathcal{B}(\ell^2(F_\alpha))$ into
$\mathcal{B}(\ell^2(\widetilde{G}))$ acting on the left coset coordinate. -/
noncomputable def embLOp {α : Type*} (β : Type*) [DecidableEq α] [DecidableEq β]
    (T : lp (fun _ : FreeGroup α ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup α ↦ ℂ) 2) :
    Htilde α β →L[ℂ] Htilde α β :=
  ((UCoset α β).toLinearIsometry.toContinuousLinearMap.comp
    (tensorLeftOp (CosetRep α β) T)).comp
    (UCoset α β).symm.toLinearIsometry.toContinuousLinearMap

theorem embLOp_apply {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : lp (fun _ : FreeGroup α ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup α ↦ ℂ) 2)
    (ξ : Htilde α β) :
    embLOp β T ξ = UCoset α β (tensorLeftOp (CosetRep α β) T ((UCoset α β).symm ξ)) := by rfl

@[simp] theorem embLOp_one {α : Type*} (β : Type*) [DecidableEq α] [DecidableEq β] :
    embLOp β (1 : lp (fun _ : FreeGroup α ↦ ℂ) 2 →L[ℂ] _) = 1 := by
  ext1 ξ
  rw [embLOp_apply, tensorLeftOp_one, one_apply_eq_self, (UCoset α β).apply_symm_apply,
    one_apply_eq_self]

/-- Isometric inclusion $\iota : \ell^2(F_\alpha) \hookrightarrow \ell^2(\widetilde{G})$
sending $\delta_g \mapsto \delta_{\iota_L(g)}$. -/
noncomputable def embLIso (α β : Type*) [DecidableEq α] [DecidableEq β] :
    lp (fun _ : FreeGroup α ↦ ℂ) 2 →L[ℂ] Htilde α β :=
  LinearIsometry.toContinuousLinearMap
    { toFun := fun ξ ↦ UCoset α β (lpTensorVec ξ (groupDelta (cosetOne α β)))
      map_add' := fun ξ η ↦ by rw [lpTensorVec_add_left, map_add]
      map_smul' := fun c ξ ↦ by rw [lpTensorVec_smul_left, map_smul]; rfl
      norm_map' := fun ξ ↦ by
        change ‖UCoset α β (lpTensorVec ξ (groupDelta (cosetOne α β)))‖ = ‖ξ‖
        rw [(UCoset α β).norm_map, norm_lpTensorVec]
        have h1 : ‖groupDelta (cosetOne α β)‖ = 1 := by
          rw [groupDelta_eq_single, lp.norm_single, norm_one]; norm_num
        rw [h1, mul_one] }

section EmbLOpAndIso

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- `embLOp` preserves addition. -/
theorem embLOp_add
    (S T : lp (fun _ : FreeGroup α ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup α ↦ ℂ) 2) :
    embLOp β (S + T) = embLOp β S + embLOp β T := by
  ext1 ξ
  rw [add_apply, embLOp_apply, embLOp_apply, embLOp_apply, tensorLeftOp_add, add_apply, map_add]

/-- `embLOp` preserves subtraction. -/
theorem embLOp_sub
    (S T : lp (fun _ : FreeGroup α ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup α ↦ ℂ) 2) :
    embLOp β (S - T) = embLOp β S - embLOp β T := by
  ext1 ξ
  rw [sub_apply, embLOp_apply, embLOp_apply, embLOp_apply, sub_eq_add_neg, ← neg_one_smul ℂ T,
    tensorLeftOp_add, tensorLeftOp_smul, add_apply, smul_apply, map_add, map_smul, neg_one_smul,
    ← sub_eq_add_neg]

/-- `embLOp` preserves scalar multiplication. -/
theorem embLOp_smul (c : ℂ)
    (T : lp (fun _ : FreeGroup α ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup α ↦ ℂ) 2) :
    embLOp β (c • T) = c • embLOp β T := by
  ext1 ξ
  rw [smul_apply, embLOp_apply, embLOp_apply, tensorLeftOp_smul, smul_apply, map_smul]

/-- `embLOp` preserves operator multiplication. -/
theorem embLOp_mul
    (S T : lp (fun _ : FreeGroup α ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup α ↦ ℂ) 2) :
    embLOp β (S * T) = embLOp β S * embLOp β T := by
  ext1 ξ
  rw [mul_apply_eq_comp, embLOp_apply, embLOp_apply, embLOp_apply,
    (UCoset α β).symm_apply_apply, tensorLeftOp_mul, mul_apply_eq_comp]

/-- `embLOp` preserves adjoints. -/
theorem embLOp_star
    (T : lp (fun _ : FreeGroup α ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup α ↦ ℂ) 2) :
    embLOp β (star T) = star (embLOp β T) := by
  ext1 ξ; apply ext_inner_left ℂ; intro η
  rw [ContinuousLinearMap.star_eq_adjoint (embLOp β T), ContinuousLinearMap.adjoint_inner_right,
    embLOp_apply, embLOp_apply, ← (UCoset α β).symm.inner_map_map η,
    ← (UCoset α β).symm.inner_map_map _ ξ, (UCoset α β).symm_apply_apply,
    (UCoset α β).symm_apply_apply, ← tensorLeftOp_star,
    ContinuousLinearMap.star_eq_adjoint (tensorLeftOp (CosetRep α β) T),
    ContinuousLinearMap.adjoint_inner_right]

/-- `embLOp` is contractive in operator norm. -/
theorem norm_embLOp_le
    (T : lp (fun _ : FreeGroup α ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup α ↦ ℂ) 2) :
    ‖embLOp β T‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun ξ ↦ ?_
  rw [embLOp_apply, (UCoset α β).norm_map]
  calc ‖tensorLeftOp (CosetRep α β) T ((UCoset α β).symm ξ)‖
      ≤ ‖tensorLeftOp (CosetRep α β) T‖ * ‖(UCoset α β).symm ξ‖ :=
        (tensorLeftOp (CosetRep α β) T).le_opNorm _
    _ ≤ ‖T‖ * ‖ξ‖ := by
        rw [(UCoset α β).symm.norm_map]
        exact mul_le_mul_of_nonneg_right (norm_tensorLeftOp_le (CosetRep α β) T) (norm_nonneg ξ)

private lemma ucoset_symm_groupDelta (x : FreeGroup α) (r : CosetRep α β) :
    (UCoset α β).symm (groupDelta (eCoset α β (x, r))) =
      lpTensorVec (groupDelta x) (groupDelta r) := by
  ext ⟨u, s⟩
  change groupDelta (eCoset α β (x, r)) (eCoset α β (u, s)) = groupDelta x u * groupDelta r s
  rw [groupDelta_eq_single, groupDelta_eq_single, groupDelta_eq_single, lp.single_apply,
    lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply, Pi.single_apply]
  have hiff : eCoset α β (u, s) = eCoset α β (x, r) ↔ u = x ∧ s = r :=
    (eCoset α β).injective.eq_iff.trans Prod.ext_iff
  simp only [hiff]
  by_cases h1 : u = x <;> by_cases h2 : s = r <;> simp [h1, h2]

/-- `embLOp` sends $\lambda_g$ on $F_\alpha$ to $\lambda_{\iota_L(g)}$ on $\widetilde{G}$. -/
theorem embLOp_leftRegularCLM (g : FreeGroup α) :
    embLOp β (leftRegularCLM (FreeGroup α) g) = leftRegularCLM (Gtilde α β) (embL α β g) := by
  refine clm_eq_of_inner_groupDelta fun w₁ w₂ ↦ ?_
  obtain ⟨⟨a, r₁⟩, rfl⟩ := (eCoset α β).surjective w₁
  obtain ⟨⟨b, r₂⟩, rfl⟩ := (eCoset α β).surjective w₂
  rw [embLOp_apply, ucoset_symm_groupDelta, tensorLeftOp_lpTensorVec, leftRegularCLM_groupDelta,
    leftRegularCLM_groupDelta, ← (UCoset α β).symm.inner_map_map,
    (UCoset α β).symm_apply_apply, ucoset_symm_groupDelta]
  have hmul : embL α β g * eCoset α β (b, r₂) = eCoset α β (g * b, r₂) := by
    simp [eCoset_apply, mul_assoc, map_mul]
  rw [hmul, ← (UCoset α β).symm.inner_map_map, ucoset_symm_groupDelta, ucoset_symm_groupDelta]

/-- `embLIso` maps basis vectors $\delta_g$ to $\delta_{\iota_L(g)}$. -/
theorem embLIso_groupDelta (g : FreeGroup α) :
    embLIso α β (groupDelta g) = groupDelta (embL α β g) := by
  ext w
  change groupDelta g ((eCoset α β).symm w).1 *
      groupDelta (cosetOne α β) ((eCoset α β).symm w).2 = groupDelta (embL α β g) w
  rw [groupDelta_eq_single, groupDelta_eq_single, groupDelta_eq_single, lp.single_apply,
    lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply, Pi.single_apply]
  have hiff : w = embL α β g ↔
      ((eCoset α β).symm w).1 = g ∧ ((eCoset α β).symm w).2 = cosetOne α β := by
    have h1 := ((eCoset α β).symm.injective.eq_iff (a := w) (b := embL α β g)).symm
    rw [eCoset_symm_embL] at h1
    exact h1.trans Prod.ext_iff
  simp only [hiff]
  by_cases h1 : ((eCoset α β).symm w).1 = g <;>
    by_cases h2 : ((eCoset α β).symm w).2 = cosetOne α β <;> simp [h1, h2]

/-- Coordinate evaluation of `(embLIso α β).adjoint`. -/
theorem embLIso_adjoint_apply (η : Htilde α β) (g : FreeGroup α) :
    (embLIso α β).adjoint η g = η (embL α β g) := by
  rw [← inner_groupDelta_left, ContinuousLinearMap.adjoint_inner_right, embLIso_groupDelta,
    inner_groupDelta_left]

/-- `embLIso` is an isometry: `(embLIso α β).adjoint.comp (embLIso α β) = 1`. -/
theorem embLIso_adjoint_comp_self :
    (embLIso α β).adjoint.comp (embLIso α β) = 1 := by
  ext1 ξ; ext g
  rw [ContinuousLinearMap.comp_apply, one_apply_eq_self, embLIso_adjoint_apply]
  change (lpTensorVec ξ (groupDelta (cosetOne α β))) ((eCoset α β).symm (embL α β g)) = ξ g
  rw [eCoset_symm_embL]
  change ξ g * groupDelta (cosetOne α β) (cosetOne α β) = ξ g
  rw [groupDelta_eq_single]; simp

/-- `embLOp` intertwines with `embLIso`. -/
theorem embLOp_comp_embLIso
    (T : lp (fun _ : FreeGroup α ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup α ↦ ℂ) 2) :
    (embLOp β T).comp (embLIso α β) = (embLIso α β).comp T := by
  ext1 ξ
  change UCoset α β (tensorLeftOp (CosetRep α β) T
      ((UCoset α β).symm (UCoset α β (lpTensorVec ξ (groupDelta (cosetOne α β)))))) =
    UCoset α β (lpTensorVec (T ξ) (groupDelta (cosetOne α β)))
  rw [(UCoset α β).symm_apply_apply, tensorLeftOp_lpTensorVec]

/-- `(embLIso α β).adjoint` intertwines with `embLOp`. -/
theorem embLIso_adjoint_comp_embLOp
    (T : lp (fun _ : FreeGroup α ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup α ↦ ℂ) 2) :
    (embLIso α β).adjoint.comp (embLOp β T) = T.comp (embLIso α β).adjoint := by
  have h := congrArg ContinuousLinearMap.adjoint (embLOp_comp_embLIso (β := β) (star T))
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ← ContinuousLinearMap.star_eq_adjoint (embLOp β (star T)), ← embLOp_star, star_star,
    ← ContinuousLinearMap.star_eq_adjoint (star T), star_star] at h
  exact h

/-- Compressing `embLOp β T` by `embLIso α β` recovers `T`. -/
theorem embLIso_adjoint_comp_embLOp_comp_embLIso
    (T : lp (fun _ : FreeGroup α ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup α ↦ ℂ) 2) :
    (embLIso α β).adjoint.comp ((embLOp β T).comp (embLIso α β)) = T := by
  rw [embLOp_comp_embLIso, ← ContinuousLinearMap.comp_assoc, embLIso_adjoint_comp_self]
  ext1 ξ; simp

/-- Action of right regular operators on `embLIso` produces elementary coset tensors. -/
theorem rightRegularCLM_embLIso_eq (r : CosetRep α β) (ξ : lp (fun _ : FreeGroup α ↦ ℂ) 2) :
    rightRegularCLM (Gtilde α β) r.1⁻¹ (embLIso α β ξ) =
      UCoset α β (lpTensorVec ξ (groupDelta r)) := by
  ext w
  obtain ⟨⟨a, s⟩, rfl⟩ := (eCoset α β).surjective w
  rw [rightRegularCLM_apply]
  change (lpTensorVec ξ (groupDelta (cosetOne α β)))
      ((eCoset α β).symm (embL α β a * s.1 * r.1⁻¹)) =
    (lpTensorVec ξ (groupDelta r)) ((eCoset α β).symm (eCoset α β (a, s)))
  rw [(eCoset α β).symm_apply_apply]
  change ξ ((eCoset α β).symm (embL α β a * s.1 * r.1⁻¹)).1 *
      groupDelta (cosetOne α β) ((eCoset α β).symm (embL α β a * s.1 * r.1⁻¹)).2 =
    ξ a * groupDelta r s
  by_cases hs : s = r
  · subst hs
    have hsimp : embL α β a * s.1 * s.1⁻¹ = embL α β a := by group
    rw [hsimp, eCoset_symm_embL, groupDelta_eq_single, groupDelta_eq_single]; simp
  · have hnot : embL α β a * s.1 * r.1⁻¹ ∉ Set.range (embL α β) := by
      rintro ⟨b, hb⟩
      have hsr : eCoset α β (a, s) = eCoset α β (b, r) := by
        simp only [eCoset_apply]
        calc embL α β a * s.1 = (embL α β a * s.1 * r.1⁻¹) * r.1 := by group
          _ = embL α β b * r.1 := by rw [hb]
      exact hs (congrArg Prod.snd ((eCoset α β).injective hsr))
    have hne : ((eCoset α β).symm (embL α β a * s.1 * r.1⁻¹)).2 ≠ cosetOne α β :=
      mt (mem_range_embL_iff_coset_eq_one _).mpr hnot
    rw [groupDelta_eq_single, groupDelta_eq_single]; simp [lp.single_apply, hs, hne]

end EmbLOpAndIso

/-! ### Left Subalgebra $M_{\mathrm{sub}} \le L(\widetilde{G})$ and Conditional Expectation -/

/-- The copy $M_{\mathrm{sub}} = \iota_L(L(F_\alpha)) \le L(\widetilde{G})$. -/
noncomputable def Msub (α β : Type*) : VonNeumannAlgebra (Htilde α β) :=
  adjoin (Set.range fun g : FreeGroup α ↦ leftRegularCLM (Gtilde α β) (embL α β g))

theorem Msub_def {α β : Type*} :
    Msub α β =
      adjoin (Set.range fun g : FreeGroup α ↦ leftRegularCLM (Gtilde α β) (embL α β g)) := by
  rfl

/-- Inclusion $M_{\mathrm{sub}} \le L(\widetilde{G})$. -/
theorem Msub_le {α β : Type*} : Msub α β ≤ groupVonNeumannAlgebra (Gtilde α β) := by
  rw [Msub_def, adjoin_le_iff]
  rintro _ ⟨g, rfl⟩
  exact leftRegularCLM_mem_groupVonNeumannAlgebra (embL α β g)

private lemma mem_commutant_groupVonNeumannAlgebra_of {G : Type*} [Group G]
    {X : lp (fun _ : G ↦ ℂ) 2 →L[ℂ] lp (fun _ : G ↦ ℂ) 2}
    (h : ∀ g : G, leftRegularCLM G g * X = X * leftRegularCLM G g) :
    X ∈ (groupVonNeumannAlgebra G).commutant := by
  rw [groupVonNeumannAlgebra_def, ← SetLike.mem_coe, coe_commutant_adjoin]
  rintro T (⟨g, rfl⟩ | hT)
  · exact h g
  · obtain ⟨g, hg⟩ := Set.mem_star.mp hT
    rw [show T = leftRegularCLM G g⁻¹ by rw [← star_leftRegularCLM, hg, star_star]]
    exact h g⁻¹

private lemma mem_commutant_Msub_of {α β : Type*}
    {X : Htilde α β →L[ℂ] Htilde α β}
    (h : ∀ g : FreeGroup α,
      leftRegularCLM (Gtilde α β) (embL α β g) * X =
        X * leftRegularCLM (Gtilde α β) (embL α β g)) :
    X ∈ (Msub α β).commutant := by
  rw [Msub, ← SetLike.mem_coe, coe_commutant_adjoin]
  rintro T (⟨g, rfl⟩ | hT)
  · exact h g
  · obtain ⟨g, hg⟩ := Set.mem_star.mp hT
    dsimp only at hg
    rw [show T = leftRegularCLM (Gtilde α β) (embL α β g⁻¹) by
      rw [map_inv, ← star_leftRegularCLM, hg, star_star]]
    exact h g⁻¹

/-- `embLOp β` maps $L(F_\alpha)$ into $M_{\mathrm{sub}}$. -/
theorem embLOp_mem_Msub {α β : Type*} [DecidableEq α] [DecidableEq β]
    {T : lp (fun _ : FreeGroup α ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup α ↦ ℂ) 2}
    (hT : T ∈ groupVonNeumannAlgebra (FreeGroup α)) :
    embLOp β T ∈ Msub α β := by
  rw [← commutant_commutant (Msub α β), mem_commutant_iff]
  intro S hS
  let slice : CosetRep α β → (lp (fun _ : FreeGroup α ↦ ℂ) 2 →L[ℂ] Htilde α β) :=
    fun r ↦ (rightRegularCLM (Gtilde α β) r.1⁻¹).comp (embLIso α β)
  have hslice_embLOp : ∀ (X : lp (fun _ : FreeGroup α ↦ ℂ) 2 →L[ℂ] _) (r : CosetRep α β),
      (embLOp β X).comp (slice r) = (slice r).comp X := fun X r ↦ by
    ext1 ξ
    simp only [ContinuousLinearMap.comp_apply, slice, rightRegularCLM_embLIso_eq, embLOp_apply,
      (UCoset α β).symm_apply_apply, tensorLeftOp_lpTensorVec]
  have hslice_delta : ∀ (g : FreeGroup α) (r : CosetRep α β),
      slice r (groupDelta g) = groupDelta (eCoset α β (g, r)) := fun g r ↦ by
    simp only [ContinuousLinearMap.comp_apply, slice, embLIso_groupDelta,
      rightRegularCLM_groupDelta, inv_inv, eCoset_apply]
  have hmat_comm : ∀ (r₁ r₂ : CosetRep α β),
      ((slice r₁).adjoint.comp (S.comp (slice r₂))) ∈
        (groupVonNeumannAlgebra (FreeGroup α)).commutant := fun r₁ r₂ ↦
    mem_commutant_groupVonNeumannAlgebra_of fun g ↦ by
      have hSg : leftRegularCLM (Gtilde α β) (embL α β g) * S =
          S * leftRegularCLM (Gtilde α β) (embL α β g) :=
        mem_commutant_iff.mp hS _ (subset_adjoin _ ⟨g, rfl⟩)
      rw [← embLOp_leftRegularCLM] at hSg
      ext1 ξ; apply ext_inner_left ℂ; intro η
      simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.adjoint_inner_right]
      have h1 := DFunLike.congr_fun (hslice_embLOp (leftRegularCLM (FreeGroup α) g) r₂) ξ
      have h2 := DFunLike.congr_fun
        (hslice_embLOp (star (leftRegularCLM (FreeGroup α) g)) r₁) η
      simp only [ContinuousLinearMap.comp_apply] at h1 h2
      rw [← ContinuousLinearMap.adjoint_inner_left (leftRegularCLM (FreeGroup α) g),
        ← ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        ← h2, ← h1, embLOp_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
      exact congrArg (fun v ↦ ⟪slice r₁ η, v⟫_ℂ)
        (by simpa [mul_apply_eq_comp] using DFunLike.congr_fun hSg (slice r₂ ξ))
  refine clm_eq_of_inner_groupDelta fun w₁ w₂ ↦ ?_
  obtain ⟨⟨a, r₁⟩, rfl⟩ := (eCoset α β).surjective w₁
  obtain ⟨⟨b, r₂⟩, rfl⟩ := (eCoset α β).surjective w₂
  rw [← hslice_delta a r₁, ← hslice_delta b r₂, mul_apply_eq_comp, mul_apply_eq_comp]
  have h1 := DFunLike.congr_fun (hslice_embLOp T r₂) (groupDelta b)
  have h2 := DFunLike.congr_fun (hslice_embLOp (star T) r₁) (groupDelta a)
  simp only [ContinuousLinearMap.comp_apply] at h1 h2
  have hcomm := DFunLike.congr_fun (mem_commutant_iff.mp (hmat_comm r₁ r₂) T hT) (groupDelta b)
  have hinner := congrArg (fun v ↦ ⟪groupDelta a, v⟫_ℂ) hcomm
  simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right] at hinner
  rw [← ContinuousLinearMap.adjoint_inner_left T, ← ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, ← h2, embLOp_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, ← h1] at hinner
  exact hinner.symm

/-- Normal trace-preserving embedding $L(F_\alpha) \hookrightarrow L(\widetilde{G})$. -/
noncomputable def embLM {α : Type*} (β : Type*) [DecidableEq α] [DecidableEq β]
    (x : groupVonNeumannAlgebra (FreeGroup α)) :
    groupVonNeumannAlgebra (Gtilde α β) :=
  ⟨embLOp β x.1, Msub_le (embLOp_mem_Msub x.2)⟩

@[simp] theorem embLM_coe {α β : Type*} [DecidableEq α] [DecidableEq β]
    (x : groupVonNeumannAlgebra (FreeGroup α)) :
    (embLM β x).1 = embLOp β x.1 := by rfl

@[simp] theorem embLM_one {α : Type*} (β : Type*) [DecidableEq α] [DecidableEq β] :
    embLM β (1 : groupVonNeumannAlgebra (FreeGroup α)) = 1 :=
  Subtype.ext (embLOp_one β)

/-- Orthogonal projection $e_M = \iota \iota^*$ onto $\ell^2(\iota_L(F_\alpha)) \subset
\ell^2(\widetilde{G})$. -/
noncomputable def embLProj (α β : Type*) [DecidableEq α] [DecidableEq β] :
    Htilde α β →L[ℂ] Htilde α β :=
  (embLIso α β).comp (embLIso α β).adjoint

theorem embLProj_def {α β : Type*} [DecidableEq α] [DecidableEq β] :
    embLProj α β = (embLIso α β).comp (embLIso α β).adjoint := by rfl

/-- Conditional expectation $\mathrm{condExpToM} : L(\widetilde{G}) \to L(F_\alpha)$
identifying $M_{\mathrm{sub}}$ with $L(F_\alpha)$. -/
noncomputable def condExpToM {α β : Type*} [DecidableEq α] [DecidableEq β]
    (x : groupVonNeumannAlgebra (Gtilde α β)) :
    groupVonNeumannAlgebra (FreeGroup α) :=
  let hM : Msub α β ≤ groupVonNeumannAlgebra (Gtilde α β) := Msub_le
  ⟨(embLIso α β).adjoint.comp ((groupCondExp hM x).1.comp (embLIso α β)), by
    rw [← commutant_commutant (groupVonNeumannAlgebra (FreeGroup α)), mem_commutant_iff]
    intro Y hY
    have hY_comm : embLOp β Y ∈ (Msub α β).commutant := mem_commutant_Msub_of fun g ↦ by
      rw [← embLOp_leftRegularCLM, ← embLOp_mul, ← embLOp_mul]
      congr 1; exact mem_commutant_iff.mp hY _ (leftRegularCLM_mem_groupVonNeumannAlgebra g)
    have hcomm := mem_commutant_iff.mp hY_comm (groupCondExp hM x).1 (groupCondExp hM x).2
    ext1 ξ; simp only [mul_apply_eq_comp, ContinuousLinearMap.comp_apply]
    have h1 := DFunLike.congr_fun (embLOp_comp_embLIso (β := β) Y) ξ
    have h2 := DFunLike.congr_fun hcomm (embLIso α β ξ)
    have h3 := DFunLike.congr_fun (embLIso_adjoint_comp_embLOp (β := β) Y)
      ((groupCondExp hM x).1 (embLIso α β ξ))
    simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp] at h1 h2 h3
    rw [← h3, ← h2, h1]⟩

section EmbLMProjAndCondExp

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- `embLM` preserves multiplication. -/
theorem embLM_mul (x y : groupVonNeumannAlgebra (FreeGroup α)) :
    embLM β (x * y) = embLM β x * embLM β y :=
  Subtype.ext (embLOp_mul x.1 y.1)

/-- `embLM` preserves adjoints. -/
theorem embLM_star (x : groupVonNeumannAlgebra (FreeGroup α)) :
    embLM β (star x) = star (embLM β x) :=
  Subtype.ext (embLOp_star x.1)

/-- `embLM` preserves addition. -/
theorem embLM_add (x y : groupVonNeumannAlgebra (FreeGroup α)) :
    embLM β (x + y) = embLM β x + embLM β y :=
  Subtype.ext (embLOp_add x.1 y.1)

/-- `embLM` preserves subtraction. -/
theorem embLM_sub (x y : groupVonNeumannAlgebra (FreeGroup α)) :
    embLM β (x - y) = embLM β x - embLM β y :=
  Subtype.ext (embLOp_sub x.1 y.1)

/-- `embLM` preserves the canonical group trace. -/
theorem groupTrace_embLM (x : groupVonNeumannAlgebra (FreeGroup α)) :
    groupTrace (Gtilde α β) (embLM β x) = groupTrace (FreeGroup α) x := by
  rw [groupTrace_apply, groupTrace_apply, embLM_coe]
  have hd : groupDelta (1 : Gtilde α β) = embLIso α β (groupDelta (1 : FreeGroup α)) := by
    rw [embLIso_groupDelta, map_one]
  rw [hd]
  have h1 := DFunLike.congr_fun (embLOp_comp_embLIso (β := β) x.1) (groupDelta (1 : FreeGroup α))
  simp only [ContinuousLinearMap.comp_apply] at h1
  rw [h1, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.comp_apply,
    embLIso_adjoint_comp_self, one_apply_eq_self]

/-- `embLProj` fixes $\delta_{\iota_L(g)}$. -/
theorem embLProj_groupDelta_mem (g : FreeGroup α) :
    embLProj α β (groupDelta (embL α β g)) = groupDelta (embL α β g) := by
  rw [embLProj, ContinuousLinearMap.comp_apply, ← embLIso_groupDelta]
  change embLIso α β (((embLIso α β).adjoint.comp (embLIso α β)) (groupDelta g)) =
    embLIso α β (groupDelta g)
  rw [embLIso_adjoint_comp_self, one_apply_eq_self]

/-- `embLProj` annihilates $\delta_w$ for $w \notin \iota_L(F_\alpha)$. -/
theorem embLProj_groupDelta_not_mem {w : Gtilde α β} (hw : w ∉ Set.range (embL α β)) :
    embLProj α β (groupDelta w) = 0 := by
  rw [embLProj, ContinuousLinearMap.comp_apply]
  have h0 : (embLIso α β).adjoint (groupDelta w) = 0 := by
    ext g
    rw [embLIso_adjoint_apply, groupDelta_eq_single, lp.single_apply, lp.coeFn_zero, Pi.zero_apply]
    simp [show embL α β g ≠ w from fun h ↦ hw ⟨g, h⟩]
  rw [h0, map_zero]

/-- `embLProj α β` coincides with the cyclic-subspace projection `subL2Proj (Msub α β)`. -/
theorem embLProj_eq_subL2Proj : embLProj α β = subL2Proj (Msub α β) := by
  have hcomm_proj : embLProj α β ∈ (Msub α β).commutant := mem_commutant_Msub_of fun g ↦ by
    rw [← embLOp_leftRegularCLM]
    change embLOp β (leftRegularCLM (FreeGroup α) g) * embLProj α β =
      embLProj α β * embLOp β (leftRegularCLM (FreeGroup α) g)
    simp only [ContinuousLinearMap.mul_def, embLProj]
    rw [← ContinuousLinearMap.comp_assoc, embLOp_comp_embLIso,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, embLIso_adjoint_comp_embLOp]
  have hrange_sub : ∀ ξ : Htilde α β, embLProj α β ξ ∈ subL2 (Msub α β) := fun ξ ↦ by
    have hdelta_mem : ∀ g : FreeGroup α, embLIso α β (groupDelta g) ∈ subL2 (Msub α β) := fun g ↦ by
      rw [embLIso_groupDelta, show groupDelta (embL α β g) =
        leftRegularCLM (Gtilde α β) (embL α β g) (groupDelta (1 : Gtilde α β)) by
          rw [leftRegularCLM_groupDelta, mul_one]]
      exact apply_mem_cyclicSubspace (M := Msub α β) (subset_adjoin _ ⟨g, rfl⟩)
        (groupDelta (1 : Gtilde α β))
    have hdiff_zero : (subL2 (Msub α β)).starProjection.comp (embLIso α β) - embLIso α β = 0 := by
      refine clm_eq_of_inner_groupDelta_het fun a b ↦ ?_
      rw [sub_apply, ContinuousLinearMap.comp_apply, zero_apply,
        Submodule.starProjection_eq_self_iff.mpr (hdelta_mem b), sub_self]
    have hEq := congrArg (fun f ↦ f ((embLIso α β).adjoint ξ)) hdiff_zero
    rw [sub_apply, ContinuousLinearMap.comp_apply, zero_apply, sub_eq_zero] at hEq
    rw [embLProj, ContinuousLinearMap.comp_apply, ← hEq]
    exact Submodule.starProjection_apply_mem (subL2 (Msub α β)) _
  have hfix_subL2 : ∀ η ∈ subL2 (Msub α β), embLProj α β η = η := fun η hη ↦ by
    let K : Submodule ℂ (Htilde α β) := LinearMap.ker (embLProj α β - 1).toLinearMap
    have hK_sub : subL2 (Msub α β) ≤ K := by
      rw [← SetLike.coe_subset_coe, subL2_def, coe_cyclicSubspace]
      refine closure_minimal ?_ (isClosed_eq (embLProj α β - 1).continuous continuous_const)
      rintro _ ⟨x, hx, rfl⟩
      change embLProj α β (x (groupDelta (1 : Gtilde α β))) - x (groupDelta (1 : Gtilde α β)) = 0
      have hcomm := DFunLike.congr_fun (mem_commutant_iff.mp hcomm_proj x hx)
        (groupDelta (1 : Gtilde α β))
      simp only [mul_apply_eq_comp] at hcomm
      have h1 : embLProj α β (groupDelta (1 : Gtilde α β)) = groupDelta (1 : Gtilde α β) := by
        rw [← map_one (embL α β)]; exact embLProj_groupDelta_mem 1
      rw [← hcomm, h1, sub_self]
    exact sub_eq_zero.mp (hK_sub hη)
  ext1 ξ; apply ext_inner_left ℂ; intro η
  have h1 : embLProj α β (subL2Proj (Msub α β) ξ) = subL2Proj (Msub α β) ξ :=
    hfix_subL2 _ (Submodule.starProjection_apply_mem (subL2 (Msub α β)) ξ)
  have h2 : subL2Proj (Msub α β) (embLProj α β η) = embLProj α β η :=
    Submodule.starProjection_eq_self_iff.mpr (hrange_sub η)
  have hsa : (embLProj α β).adjoint = embLProj α β := by
    rw [embLProj, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
  calc ⟪η, embLProj α β ξ⟫_ℂ
      = ⟪embLProj α β η, ξ⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_left, hsa]
    _ = ⟪subL2Proj (Msub α β) (embLProj α β η), ξ⟫_ℂ := by rw [h2]
    _ = ⟪embLProj α β η, subL2Proj (Msub α β) ξ⟫_ℂ :=
        Submodule.inner_starProjection_left_eq_right (subL2 (Msub α β)) _ _
    _ = ⟪η, embLProj α β (subL2Proj (Msub α β) ξ)⟫_ℂ := by
        rw [← ContinuousLinearMap.adjoint_inner_right, hsa]
    _ = ⟪η, subL2Proj (Msub α β) ξ⟫_ℂ := by rw [h1]

/-- Lifting `condExpToM x` back to $L(\widetilde{G})$ recovers `groupCondExp Msub_le x`. -/
theorem embLM_condExpToM (x : groupVonNeumannAlgebra (Gtilde α β)) :
    embLM β (condExpToM x) =
      ⟨(groupCondExp (Msub_le (α := α) (β := β)) x).1,
        Msub_le (groupCondExp (Msub_le (α := α) (β := β)) x).2⟩ := by
  let hM : Msub α β ≤ groupVonNeumannAlgebra (Gtilde α β) := Msub_le
  apply Subtype.ext
  have hdiff : ((embLM β (condExpToM x)).1 - (groupCondExp hM x).1)
      (groupDelta (1 : Gtilde α β)) = 0 := by
    rw [sub_apply, embLM_coe, groupCondExp_apply_delta]
    have h1 : embLOp β (condExpToM x).1 (groupDelta (1 : Gtilde α β)) =
        embLProj α β ((groupCondExp hM x).1 (groupDelta (1 : Gtilde α β))) := by
      have hd : groupDelta (1 : Gtilde α β) = embLIso α β (groupDelta (1 : FreeGroup α)) := by
        rw [embLIso_groupDelta, map_one]
      rw [hd]
      have hcomp := DFunLike.congr_fun
        (embLOp_comp_embLIso (β := β) (condExpToM x).1) (groupDelta (1 : FreeGroup α))
      simp only [ContinuousLinearMap.comp_apply] at hcomp; rw [hcomp]; rfl
    rw [h1, embLProj_eq_subL2Proj, groupCondExp_apply_delta, subL2Proj_def]
    have hmem : (subL2 (Msub α β)).starProjection (x.1 (groupDelta (1 : Gtilde α β))) ∈
        subL2 (Msub α β) := Submodule.starProjection_apply_mem (subL2 (Msub α β)) _
    rw [Submodule.starProjection_eq_self_iff.mpr hmem, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_apply_groupDelta_one'
    (sub_mem (embLM β (condExpToM x)).2 (hM (groupCondExp hM x).2)) hdiff)

/-- `condExpToM` preserves positivity. -/
theorem condExpToM_nonneg {x : groupVonNeumannAlgebra (Gtilde α β)} (hx : 0 ≤ x.1) :
    0 ≤ (condExpToM x).1 := by
  let hM : Msub α β ≤ groupVonNeumannAlgebra (Gtilde α β) := Msub_le
  have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp ((groupCondExp hM).map_nonneg hx)
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff]
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · change ⟪(embLIso α β).adjoint ((groupCondExp hM x).1 (embLIso α β u)), v⟫_ℂ =
      ⟪u, (embLIso α β).adjoint ((groupCondExp hM x).1 (embLIso α β v))⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    exact hp.isSymmetric (embLIso α β u) (embLIso α β v)
  · change 0 ≤ ⟪(embLIso α β).adjoint ((groupCondExp hM x).1 (embLIso α β u)), u⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left]; exact hp.inner_nonneg_left (embLIso α β u)

/-- `condExpToM` preserves the canonical group trace. -/
theorem groupTrace_condExpToM (x : groupVonNeumannAlgebra (Gtilde α β)) :
    groupTrace (FreeGroup α) (condExpToM x) = groupTrace (Gtilde α β) x := by
  rw [← groupTrace_embLM (β := β), embLM_condExpToM, groupTrace_groupCondExp]

/-- Right $L(F_\alpha)$-bimodule property of `condExpToM`. -/
theorem condExpToM_mul_right (x : groupVonNeumannAlgebra (Gtilde α β))
    (a : groupVonNeumannAlgebra (FreeGroup α)) :
    condExpToM (x * embLM β a) = condExpToM x * a := by
  let hM : Msub α β ≤ groupVonNeumannAlgebra (Gtilde α β) := Msub_le
  apply Subtype.ext
  have h1 := embLM_condExpToM (x * embLM β a)
  have h2 : (groupCondExp hM (x * embLM β a)).1 =
      (groupCondExp hM x).1 * (embLM β a).1 :=
    congrArg Subtype.val (groupCondExp_mul_right hM x ⟨(embLM β a).1, embLOp_mem_Msub a.2⟩)
  have h3 : embLOp β (condExpToM (x * embLM β a)).1 = embLOp β (condExpToM x * a).1 := by
    calc embLOp β (condExpToM (x * embLM β a)).1
        = (groupCondExp hM (x * embLM β a)).1 := congrArg Subtype.val h1
      _ = (groupCondExp hM x).1 * embLOp β a.1 := h2
      _ = embLOp β (condExpToM x).1 * embLOp β a.1 := by
          rw [← congrArg Subtype.val (embLM_condExpToM x)]; rfl
      _ = embLOp β (condExpToM x * a).1 := (embLOp_mul (β := β) (condExpToM x).1 a.1).symm
  have h4 := congrArg (fun T ↦ (embLIso α β).adjoint.comp (T.comp (embLIso α β))) h3
  simpa only [embLIso_adjoint_comp_embLOp_comp_embLIso] using h4

/-- `condExpToM` is contractive in operator norm. -/
theorem norm_condExpToM_le (x : groupVonNeumannAlgebra (Gtilde α β)) :
    ‖(condExpToM x).1‖ ≤ ‖x.1‖ := by
  let hM : Msub α β ≤ groupVonNeumannAlgebra (Gtilde α β) := Msub_le
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x.1) fun ξ ↦ ?_
  change ‖(embLIso α β).adjoint ((groupCondExp hM x).1 (embLIso α β ξ))‖ ≤ ‖x.1‖ * ‖ξ‖
  have h1 : ‖(embLIso α β).adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun η ↦ by
      rw [one_mul]; exact (embLIso_isometry_norm η).le
  have h2 : ‖embLIso α β ξ‖ = ‖ξ‖ := embLIso_isometry_norm ξ
  calc ‖(embLIso α β).adjoint ((groupCondExp hM x).1 (embLIso α β ξ))‖
      ≤ ‖(embLIso α β).adjoint‖ * ‖(groupCondExp hM x).1 (embLIso α β ξ)‖ :=
        (embLIso α β).adjoint.le_opNorm _
    _ ≤ 1 * (‖(groupCondExp hM x).1‖ * ‖embLIso α β ξ‖) :=
        mul_le_mul h1 ((groupCondExp hM x).1.le_opNorm _) (norm_nonneg _) zero_le_one
    _ ≤ ‖x.1‖ * ‖ξ‖ := by
        rw [one_mul, h2]
        exact mul_le_mul_of_nonneg_right (norm_groupCondExp_le hM x) (norm_nonneg ξ)
where
  embLIso_isometry_norm (η : lp (fun _ : FreeGroup α ↦ ℂ) 2) :
      ‖embLIso α β η‖ = ‖η‖ := by
    change ‖UCoset α β (lpTensorVec η (groupDelta (cosetOne α β)))‖ = ‖η‖
    rw [(UCoset α β).norm_map, norm_lpTensorVec]
    have h1 : ‖groupDelta (cosetOne α β)‖ = 1 := by
      rw [groupDelta_eq_single, lp.norm_single, norm_one]; norm_num
    rw [h1, mul_one]

private lemma exists_sqrt_in_vna {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    {a : M} (ha : 0 ≤ a.1) :
    ∃ s : M, IsSelfAdjoint s.1 ∧ s * star s = a := by
  let s : M := ⟨cfc Real.sqrt a.1, M.cfc_mem Real.sqrt a.2⟩
  have hs_sa : IsSelfAdjoint s.1 := by
    change star (cfc Real.sqrt a.1) = cfc Real.sqrt a.1; rw [← cfc_star]; simp
  have hs_sq : s.1 * s.1 = a.1 := by
    rw [show s.1 = cfc Real.sqrt a.1 from rfl,
      ← cfc_mul (f := Real.sqrt) (g := Real.sqrt) (a := a.1)
        (hf := Real.continuous_sqrt.continuousOn) (hg := Real.continuous_sqrt.continuousOn),
      cfc_congr fun t ht ↦ Real.mul_self_sqrt (spectrum_nonneg_of_nonneg ha ht),
      cfc_id' ℝ a.1 (ha := ha.isSelfAdjoint)]
  refine ⟨s, hs_sa, Subtype.ext ?_⟩
  change s.1 * star s.1 = a.1; rw [hs_sa.star_eq, hs_sq]

private lemma norm_apply_delta_one_sq_eq_groupTrace {G : Type*} [Group G]
    (y : groupVonNeumannAlgebra G) :
    (‖y.1 (groupDelta (1 : G))‖ : ℂ) ^ 2 = groupTrace G (y * star y) := by
  rw [(isTracialState_groupTrace G).map_mul_comm, groupTrace_apply]
  change _ = ⟪groupDelta (1 : G), (star y.1 * y.1) (groupDelta (1 : G))⟫_ℂ
  rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.star_eq_adjoint, star_star, inner_self_eq_norm_sq_to_K]; rfl

private lemma inner_leftRegular_mul_delta_one {G : Type*} [Group G]
    (y : groupVonNeumannAlgebra G) (g₁ g₂ : G) :
    ⟪(leftRegularCLM G g₁ * y.1) (groupDelta (1 : G)),
      (leftRegularCLM G g₂ * y.1) (groupDelta (1 : G))⟫_ℂ =
      groupTrace G (y * star y * leftRegularElem G (g₁⁻¹ * g₂)) := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← mul_apply_eq_comp, star_mul, star_leftRegularCLM]
  have hmul : (star y.1 * leftRegularCLM G g₁⁻¹) * (leftRegularCLM G g₂ * y.1) =
      (star y * leftRegularElem G (g₁⁻¹ * g₂) * y).1 := by
    change _ = star y.1 * leftRegularCLM G (g₁⁻¹ * g₂) * y.1
    rw [leftRegularCLM_mul]; simp only [mul_assoc]
  rw [hmul, ← groupTrace_apply,
    (isTracialState_groupTrace G).map_mul_comm (star y * leftRegularElem G (g₁⁻¹ * g₂)) y,
    ← mul_assoc]

/-- **Right-multiplication norm identity:** for every $x \in L(\widetilde{G})$, setting
$s = \sqrt{\mathrm{condExpToM}(x x^*)} \in L(F_\alpha)$, we have
$\|R_x(\iota \xi)\| = \|R_s \xi\|$ for all $\xi \in \ell^2(F_\alpha)$, together with
$\|s\| \le \|x\|$ and $\|s \delta_1\| = \|x \delta_1\|$. -/
theorem exists_sqrt_rightMulOp_embLIso_eq (x : groupVonNeumannAlgebra (Gtilde α β)) :
    ∃ s : groupVonNeumannAlgebra (FreeGroup α),
      ‖s.1‖ ≤ ‖x.1‖ ∧
      ‖s.1 (groupDelta (1 : FreeGroup α))‖ = ‖x.1 (groupDelta (1 : Gtilde α β))‖ ∧
      ∀ ξ : lp (fun _ : FreeGroup α ↦ ℂ) 2,
        ‖rightMulOp x (embLIso α β ξ)‖ = ‖rightMulOp s ξ‖ := by
  let a : groupVonNeumannAlgebra (FreeGroup α) := condExpToM (x * star x)
  have hx_nn : 0 ≤ (x * star x).1 := by
    change 0 ≤ x.1 * star x.1
    rw [show x.1 * star x.1 = star (star x.1) * star x.1 by rw [star_star]]
    exact star_mul_self_nonneg (star x.1)
  obtain ⟨s, hs_sa, hs_mul_star⟩ :=
    exists_sqrt_in_vna (groupVonNeumannAlgebra (FreeGroup α)) (condExpToM_nonneg hx_nn)
  have hs_sq : s.1 * s.1 = a.1 := by
    have h := congrArg Subtype.val hs_mul_star; change s.1 * star s.1 = a.1 at h
    rwa [hs_sa.star_eq] at h
  have hs_norm : ‖s.1‖ ≤ ‖x.1‖ := by
    have h1 : ‖s.1‖ ^ 2 = ‖a.1‖ := by
      rw [sq, ← CStarRing.norm_star_mul_self, hs_sa.star_eq, hs_sq]
    have h2 : ‖a.1‖ ≤ ‖x.1‖ ^ 2 := by
      calc ‖a.1‖ ≤ ‖(x * star x).1‖ := norm_condExpToM_le (x * star x)
        _ = ‖star (star x.1) * star x.1‖ := by change ‖x.1 * star x.1‖ = _; rw [star_star]
        _ = ‖star x.1‖ * ‖star x.1‖ := CStarRing.norm_star_mul_self (x := star x.1)
        _ = ‖x.1‖ ^ 2 := by rw [norm_star, sq]
    nlinarith [norm_nonneg s.1, norm_nonneg x.1]
  have hs_delta :
      ‖s.1 (groupDelta (1 : FreeGroup α))‖ = ‖x.1 (groupDelta (1 : Gtilde α β))‖ := by
    have hEqC : (‖s.1 (groupDelta (1 : FreeGroup α))‖ : ℂ) ^ 2 =
        (‖x.1 (groupDelta (1 : Gtilde α β))‖ : ℂ) ^ 2 := by
      rw [norm_apply_delta_one_sq_eq_groupTrace, norm_apply_delta_one_sq_eq_groupTrace,
        hs_mul_star, groupTrace_condExpToM (β := β)]
    have hEqR : ‖s.1 (groupDelta (1 : FreeGroup α))‖ ^ 2 =
        ‖x.1 (groupDelta (1 : Gtilde α β))‖ ^ 2 := by
      simpa only [← Complex.ofReal_pow, Complex.ofReal_re] using congrArg Complex.re hEqC
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hEqR
  have hop_eq : ((rightMulOp x).comp (embLIso α β)).adjoint.comp
        ((rightMulOp x).comp (embLIso α β)) =
      (rightMulOp s).adjoint.comp (rightMulOp s) := by
    refine clm_eq_of_inner_groupDelta fun g₁ g₂ ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
    rw [embLIso_groupDelta, embLIso_groupDelta]
    have hRx : ∀ g : FreeGroup α, rightMulOp x (groupDelta (embL α β g)) =
        (leftRegularCLM (Gtilde α β) (embL α β g) * x.1)
          (groupDelta (1 : Gtilde α β)) := fun g ↦ by
      simpa [leftRegularCLM_groupDelta] using
        rightMulOp_apply_delta x (leftRegularElem (Gtilde α β) (embL α β g))
    have hRs : ∀ g : FreeGroup α, rightMulOp s (groupDelta g) =
        (leftRegularCLM (FreeGroup α) g * s.1) (groupDelta (1 : FreeGroup α)) := fun g ↦ by
      simpa [leftRegularCLM_groupDelta] using
        rightMulOp_apply_delta s (leftRegularElem (FreeGroup α) g)
    rw [hRx g₁, hRx g₂, hRs g₁, hRs g₂, inner_leftRegular_mul_delta_one,
      inner_leftRegular_mul_delta_one]
    have helem : leftRegularElem (Gtilde α β) ((embL α β g₁)⁻¹ * embL α β g₂) =
        embLM β (leftRegularElem (FreeGroup α) (g₁⁻¹ * g₂)) := by
      apply Subtype.ext; change leftRegularCLM (Gtilde α β) ((embL α β g₁)⁻¹ * embL α β g₂) =
        embLOp β (leftRegularCLM (FreeGroup α) (g₁⁻¹ * g₂))
      rw [embLOp_leftRegularCLM, map_mul, map_inv]
    rw [helem, hs_mul_star, ← condExpToM_mul_right, groupTrace_condExpToM]
  refine ⟨s, hs_norm, hs_delta, fun ξ ↦ ?_⟩
  have hinner := congrArg (fun T ↦ ⟪ξ, T ξ⟫_ℂ) hop_eq
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    inner_self_eq_norm_sq_to_K] at hinner
  have hsq : ‖rightMulOp x (embLIso α β ξ)‖ ^ 2 = ‖rightMulOp s ξ‖ ^ 2 := by
    simpa only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] using
      congrArg Complex.re hinner
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end EmbLMProjAndCondExp

/-! ### Coarse-Bimodule Co-Isometry `coarseProj` and Bimodule Equivariance -/

/-- The ancilla index type $\mathrm{MidWord}\;\alpha\;\beta \times F_\alpha$ for the coarse bimodule
$\ell^2(F_\alpha) \otimes \ell^2(\mathrm{MidWord}\;\alpha\;\beta \times F_\alpha)$. -/
abbrev CoarseAnc (α β : Type*) [DecidableEq α] [DecidableEq β] : Type _ :=
  MidWord α β × FreeGroup α

/-- The coarse-bimodule Hilbert space
$\ell^2(F_\alpha \times (\mathrm{MidWord}\;\alpha\;\beta \times F_\alpha))$. -/
abbrev Hcoarse (α β : Type*) [DecidableEq α] [DecidableEq β] : Type _ :=
  lp (fun _ : FreeGroup α × CoarseAnc α β ↦ ℂ) 2

/-- Partition bijection
$F_\alpha \oplus (F_\alpha \times \mathrm{CoarseAnc}\;\alpha\;\beta) \simeq \widetilde{G}$. -/
def eSplit (α β : Type*) [DecidableEq α] [DecidableEq β] :
    FreeGroup α ⊕ (FreeGroup α × CoarseAnc α β) ≃ Gtilde α β where
  toFun s := s.elim (embL α β) (fun p ↦ (eMid α β p).1)
  invFun w :=
    if h : ((eCoset α β).symm w).2 = cosetOne α β then Sum.inl ((eCoset α β).symm w).1
    else Sum.inr ((eMid α β).symm ⟨w, mt (mem_range_embL_iff_coset_eq_one w).mp h⟩)
  left_inv s := by
    cases s with
    | inl g => simp [eCoset_symm_embL]
    | inr p =>
        have hne : ((eCoset α β).symm (eMid α β p).1).2 ≠ cosetOne α β :=
          mt (mem_range_embL_iff_coset_eq_one (eMid α β p).1).mpr (eMid α β p).2
        simp only [Sum.elim_inr, hne, ↓reduceDIte]
        exact congrArg Sum.inr ((eMid α β).symm_apply_apply p)
  right_inv w := by
    by_cases h : ((eCoset α β).symm w).2 = cosetOne α β
    · simp only [h, ↓reduceDIte, Sum.elim_inl]
      have hw := (eCoset α β).apply_symm_apply w
      rw [eCoset_apply, h, cosetOne_coe, mul_one] at hw; exact hw
    · simp only [h, ↓reduceDIte, Sum.elim_inr]
      exact congrArg Subtype.val ((eMid α β).apply_symm_apply _)

private lemma memℓp_inrIso {α β : Type*} [DecidableEq α] [DecidableEq β] (ξ : Hcoarse α β) :
    Memℓp (fun s : FreeGroup α ⊕ (FreeGroup α × CoarseAnc α β) ↦
      s.elim (fun _ ↦ (0 : ℂ)) (fun p ↦ ξ p)) 2 := by
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal), h2]
  have hξ := (lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  rw [h2] at hξ
  have hsum : Summable (fun s : FreeGroup α ⊕ (FreeGroup α × CoarseAnc α β) ↦
      s.elim (fun _ ↦ (0 : ℝ)) (fun p ↦ ‖ξ p‖ ^ (2 : ℝ))) :=
    Summable.sum _ summable_zero hξ
  refine hsum.congr fun s ↦ ?_
  cases s <;> simp

/-- Isometric inclusion of the coarse-bimodule space into $\ell^2(\widetilde{G})$ via `eMid`. -/
noncomputable def coarseIso (α β : Type*) [DecidableEq α] [DecidableEq β] :
    Hcoarse α β →L[ℂ] Htilde α β :=
  let inrIso : Hcoarse α β →ₗᵢ[ℂ]
      lp (fun _ : FreeGroup α ⊕ (FreeGroup α × CoarseAnc α β) ↦ ℂ) 2 :=
    { toFun := fun ξ ↦ ⟨fun s ↦ s.elim (fun _ ↦ 0) (fun p ↦ ξ p), memℓp_inrIso ξ⟩
      map_add' := fun ξ η ↦ by
        ext s; simp only [lp.coeFn_add, Pi.add_apply]; cases s <;> simp
      map_smul' := fun c ξ ↦ by
        ext s; simp only [lp.coeFn_smul, Pi.smul_apply]; cases s <;> simp
      norm_map' := fun ξ ↦ by
        change ‖(⟨fun s ↦ s.elim (fun _ ↦ 0) (fun p ↦ ξ p), memℓp_inrIso ξ⟩ :
          lp (fun _ : FreeGroup α ⊕ (FreeGroup α × CoarseAnc α β) ↦ ℂ) 2)‖ = ‖ξ‖
        have hsq : ‖(⟨fun s ↦ s.elim (fun _ ↦ 0) (fun p ↦ ξ p), memℓp_inrIso ξ⟩ :
            lp (fun _ : FreeGroup α ⊕ (FreeGroup α × CoarseAnc α β) ↦ ℂ) 2)‖ ^ 2 =
            ‖ξ‖ ^ 2 := by
          rw [lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
          have hξ2 : Summable (fun p : FreeGroup α × CoarseAnc α β ↦ ‖ξ p‖ ^ 2) :=
            ((lp.memℓp ξ).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).congr fun p ↦ by
              simp
          have hsum := Summable.tsum_sum
            (f := fun s : FreeGroup α ⊕ (FreeGroup α × CoarseAnc α β) ↦
              s.elim (fun _ ↦ (0 : ℝ)) (fun p ↦ ‖ξ p‖ ^ 2)) summable_zero hξ2
          simp only [Sum.elim_inl, Sum.elim_inr, tsum_zero, zero_add] at hsum
          rw [← hsum]; refine tsum_congr fun s ↦ ?_; cases s <;> simp
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  (lpCongrEquiv (eSplit α β)).toLinearIsometry.toContinuousLinearMap.comp
    inrIso.toContinuousLinearMap

/-- Co-isometric projection $\mathrm{coarseProj} = \mathrm{coarseIso}^* : \ell^2(\widetilde{G})
\to \ell^2(F_\alpha \times (\mathrm{MidWord}\;\alpha\;\beta \times F_\alpha))$. -/
noncomputable def coarseProj (α β : Type*) [DecidableEq α] [DecidableEq β] :
    Htilde α β →L[ℂ] Hcoarse α β :=
  (coarseIso α β).adjoint

theorem coarseProj_def {α β : Type*} [DecidableEq α] [DecidableEq β] :
    coarseProj α β = (coarseIso α β).adjoint := by rfl

/-- Right action $1_{F_\alpha} \otimes (1_{\mathrm{MidWord}} \otimes S)$ on `Hcoarse α β`. -/
noncomputable def coarseRightOp {α : Type*} (β : Type*) [DecidableEq α] [DecidableEq β]
    (S : lp (fun _ : FreeGroup α ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup α ↦ ℂ) 2) :
    Hcoarse α β →L[ℂ] Hcoarse α β :=
  tensorRightOp (FreeGroup α) (tensorRightOp (MidWord α β) S)

theorem coarseRightOp_def {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : lp (fun _ : FreeGroup α ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup α ↦ ℂ) 2) :
    coarseRightOp β S = tensorRightOp (FreeGroup α) (tensorRightOp (MidWord α β) S) := by rfl

section CoarseLemmas

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

private lemma groupDelta_prod {A B : Type*} (a : A) (b : B) :
    groupDelta (a, b) = lpTensorVec (groupDelta a) (groupDelta b) := by
  classical
  rw [groupDelta_eq_single, groupDelta_eq_single, groupDelta_eq_single, lpTensorVec_single]

private lemma eMid_eq_iff (a gL : FreeGroup α) (m' m : MidWord α β) (b gR : FreeGroup α) :
    embL α β a * m'.1 * embL α β b = embL α β gL * m.1 * embL α β gR ↔
      (a, (m', b)) = (gL, (m, gR)) :=
  ⟨fun h ↦ (eMid α β).injective (Subtype.ext h), fun h ↦ by cases h; rfl⟩

/-- `coarseIso` vanishes on the left free-factor subgroup $\iota_L(F_\alpha)$. -/
theorem coarseIso_apply_embL (ξ : Hcoarse α β) (g : FreeGroup α) :
    coarseIso α β ξ (embL α β g) = 0 := by
  rw [coarseIso, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, lpCongrEquiv_apply]
  change ((eSplit α β).symm (embL α β g)).elim (fun _ ↦ (0 : ℂ)) (fun p ↦ ξ p) = 0
  have h : (eSplit α β).symm (embL α β g) = Sum.inl g :=
    (eSplit α β).symm_apply_apply (Sum.inl g)
  rw [h]; rfl

/-- Evaluation of `coarseIso α β ξ` at middle words $\iota_L(g_L) m \iota_L(g_R)$. -/
theorem coarseIso_apply_mid (ξ : Hcoarse α β) (gL : FreeGroup α) (m : MidWord α β)
    (gR : FreeGroup α) :
    coarseIso α β ξ (embL α β gL * m.1 * embL α β gR) = ξ (gL, (m, gR)) := by
  rw [coarseIso, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, lpCongrEquiv_apply]
  change ((eSplit α β).symm (embL α β gL * m.1 * embL α β gR)).elim
      (fun _ ↦ (0 : ℂ)) (fun p ↦ ξ p) = _
  have h : (eSplit α β).symm (embL α β gL * m.1 * embL α β gR) = Sum.inr (gL, (m, gR)) :=
    (eSplit α β).symm_apply_apply (Sum.inr (gL, (m, gR)))
  rw [h]; rfl

/-- `coarseIso` maps basis vectors $\delta_{(g_L, (m, g_R))}$ to
$\delta_{\iota_L(g_L) m \iota_L(g_R)}$. -/
theorem coarseIso_groupDelta (gL : FreeGroup α) (m : MidWord α β) (gR : FreeGroup α) :
    coarseIso α β (groupDelta (gL, (m, gR))) =
      groupDelta (embL α β gL * m.1 * embL α β gR) := by
  ext w
  by_cases hw : w ∈ Set.range (embL α β)
  · rcases hw with ⟨g, rfl⟩
    rw [coarseIso_apply_embL, groupDelta_eq_single, lp.single_apply]
    have hne : embL α β g ≠ embL α β gL * m.1 * embL α β gR :=
      fun h ↦ (eMid α β (gL, (m, gR))).2 ⟨g, h⟩
    simp [hne]
  · obtain ⟨⟨a, m', b⟩, hEq⟩ := (eMid α β).surjective ⟨w, hw⟩
    have hw_eq : w = embL α β a * m'.1 * embL α β b := (congrArg Subtype.val hEq).symm
    rw [hw_eq, coarseIso_apply_mid, groupDelta_eq_single, groupDelta_eq_single,
      lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
    simp only [eMid_eq_iff]

/-- `coarseProj` projects onto the orthogonal complement of `embLProj`. -/
theorem coarseProj_adjoint_comp_self :
    (coarseProj α β).adjoint.comp (coarseProj α β) = 1 - embLProj α β := by
  refine clm_eq_of_inner_groupDelta fun w₁ w₂ ↦ ?_
  rw [coarseProj, ContinuousLinearMap.adjoint_adjoint, sub_apply, one_apply_eq_self]
  by_cases hw : w₂ ∈ Set.range (embL α β)
  · rcases hw with ⟨g, rfl⟩
    rw [embLProj_groupDelta_mem, sub_self, inner_zero_right]
    have h0 : (coarseIso α β).adjoint (groupDelta (embL α β g)) = 0 := by
      ext ⟨gL, m, gR⟩
      rw [← inner_groupDelta_left, ContinuousLinearMap.adjoint_inner_right, coarseIso_groupDelta,
        inner_groupDelta_left, groupDelta_eq_single, lp.single_apply, lp.coeFn_zero, Pi.zero_apply]
      have hne : embL α β gL * m.1 * embL α β gR ≠ embL α β g :=
        fun h ↦ (eMid α β (gL, (m, gR))).2 ⟨g, h.symm⟩
      simp [hne]
    rw [ContinuousLinearMap.comp_apply, h0, map_zero, inner_zero_right]
  · rw [embLProj_groupDelta_not_mem hw, sub_zero]
    obtain ⟨⟨gL, m, gR⟩, hEq⟩ := (eMid α β).surjective ⟨w₂, hw⟩
    have hw2 : w₂ = embL α β gL * m.1 * embL α β gR := (congrArg Subtype.val hEq).symm
    rw [hw2, ← coarseIso_groupDelta gL m gR, ContinuousLinearMap.comp_apply]
    have hinv : (coarseIso α β).adjoint (coarseIso α β (groupDelta (gL, (m, gR)))) =
        groupDelta (gL, (m, gR)) := by
      ext ⟨a, m', b⟩
      rw [← inner_groupDelta_left, ContinuousLinearMap.adjoint_inner_right, coarseIso_groupDelta,
        coarseIso_groupDelta, inner_groupDelta_left, groupDelta_eq_single, groupDelta_eq_single,
        lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
      simp only [eMid_eq_iff]
    rw [hinv]

/-- Pythagorean identity $\| \mathrm{coarseProj}(\xi) \|^2 + \| \mathrm{embLProj}(\xi) \|^2 =
\| \xi \|^2$. -/
theorem norm_sq_coarseProj_add_embLProj (ξ : Htilde α β) :
    ‖coarseProj α β ξ‖ ^ 2 + ‖embLProj α β ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by
  have h1 : ⟪ξ, ((coarseProj α β).adjoint.comp (coarseProj α β)) ξ⟫_ℂ =
      ⟪ξ, (1 - embLProj α β) ξ⟫_ℂ :=
    congrArg (fun T ↦ ⟪ξ, T ξ⟫_ℂ) coarseProj_adjoint_comp_self
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
    sub_apply, one_apply_eq_self, inner_sub_right] at h1
  have he : ⟪ξ, embLProj α β ξ⟫_ℂ = ⟪embLProj α β ξ, embLProj α β ξ⟫_ℂ := by
    have hidem : (embLProj α β).adjoint.comp (embLProj α β) = embLProj α β := by
      rw [embLProj, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
        ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc (embLIso α β).adjoint,
        embLIso_adjoint_comp_self]
      ext1 η; simp
    conv_lhs => rw [← hidem]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  rw [he, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K] at h1
  have hsub : ‖coarseProj α β ξ‖ ^ 2 = ‖ξ‖ ^ 2 - ‖embLProj α β ξ‖ ^ 2 := by
    simpa only [Complex.sub_re, Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re]
      using congrArg Complex.re h1
  linarith

/-- Left $L(F_\alpha)$-intertwining of `embLOp` and `coarseIso`. -/
theorem embLOp_comp_coarseIso
    (T : lp (fun _ : FreeGroup α ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup α ↦ ℂ) 2) :
    (embLOp β T).comp (coarseIso α β) =
      (coarseIso α β).comp (tensorLeftOp (CoarseAnc α β) T) := by
  refine clm_eq_of_inner_groupDelta_het fun w p ↦ ?_
  rcases p with ⟨gL, m, gR⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, coarseIso_groupDelta]
  let r : CosetRep α β := ⟨m.1 * embL α β gR, midWord_mul_embL_startsNotInl m gR⟩
  have hvec : groupDelta (embL α β gL * m.1 * embL α β gR) =
      UCoset α β (lpTensorVec (groupDelta gL) (groupDelta r)) := by
    rw [← rightRegularCLM_embLIso_eq r (groupDelta gL), embLIso_groupDelta,
      rightRegularCLM_groupDelta, inv_inv, mul_assoc]
  rw [hvec, embLOp_apply, (UCoset α β).symm_apply_apply, tensorLeftOp_lpTensorVec,
    groupDelta_prod gL (m, gR), tensorLeftOp_lpTensorVec, inner_groupDelta_left,
    inner_groupDelta_left]
  by_cases hw : w ∈ Set.range (embL α β)
  · rcases hw with ⟨a, rfl⟩
    rw [coarseIso_apply_embL]
    change (lpTensorVec (T (groupDelta gL)) (groupDelta r)) ((eCoset α β).symm (embL α β a)) = 0
    rw [eCoset_symm_embL]
    change (T (groupDelta gL)) a * groupDelta r (cosetOne α β) = 0
    have hne : cosetOne α β ≠ r :=
      fun h ↦ midWord_mul_embL_ne_one m gR (congrArg Subtype.val h).symm
    rw [groupDelta_eq_single r, lp.single_apply]; simp [hne]
  · obtain ⟨⟨a, m', b⟩, hEq⟩ := (eMid α β).surjective ⟨w, hw⟩
    have hw_eq : w = embL α β a * m'.1 * embL α β b := (congrArg Subtype.val hEq).symm
    rw [hw_eq, coarseIso_apply_mid]
    let s : CosetRep α β := ⟨m'.1 * embL α β b, midWord_mul_embL_startsNotInl m' b⟩
    have hcos : (eCoset α β).symm (embL α β a * m'.1 * embL α β b) = (a, s) := by
      rw [mul_assoc]; exact (eCoset α β).symm_apply_apply (a, s)
    change (lpTensorVec (T (groupDelta gL)) (groupDelta r))
        ((eCoset α β).symm (embL α β a * m'.1 * embL α β b)) =
      (T (groupDelta gL)) a * groupDelta (m, gR) (m', b)
    rw [hcos]
    change (T (groupDelta gL)) a * groupDelta r s =
      (T (groupDelta gL)) a * groupDelta (m, gR) (m', b)
    rw [groupDelta_eq_single r, groupDelta_eq_single (m, gR), lp.single_apply, lp.single_apply,
      Pi.single_apply, Pi.single_apply]
    have hiff : s = r ↔ (m', b) = (m, gR) := by
      refine ⟨fun hsr ↦ ?_, fun h ↦ by cases h; rfl⟩
      have hval : embL α β 1 * m'.1 * embL α β b = embL α β 1 * m.1 * embL α β gR := by
        simpa only [map_one, one_mul] using congrArg Subtype.val hsr
      exact congrArg Prod.snd ((eMid α β).injective
        (show eMid α β (1, (m', b)) = eMid α β (1, (m, gR)) from Subtype.ext hval))
    simp only [hiff]

/-- **Left $L(F_\alpha)$-equivariance of `coarseProj`:**
$\mathrm{coarseProj} \circ \mathrm{embLOp}(T) = (T \otimes 1_{\mathrm{CoarseAnc}}) \circ
\mathrm{coarseProj}$ for every $T \in \mathcal{B}(\ell^2(F_\alpha))$. -/
theorem coarseProj_comp_embLOp
    (T : lp (fun _ : FreeGroup α ↦ ℂ) 2 →L[ℂ] lp (fun _ : FreeGroup α ↦ ℂ) 2) :
    (coarseProj α β).comp (embLOp β T) =
      (tensorLeftOp (CoarseAnc α β) T).comp (coarseProj α β) := by
  have h := congrArg ContinuousLinearMap.adjoint (embLOp_comp_coarseIso (β := β) (star T))
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ← ContinuousLinearMap.star_eq_adjoint (embLOp β (star T)), ← embLOp_star, star_star,
    ← ContinuousLinearMap.star_eq_adjoint (tensorLeftOp (CoarseAnc α β) (star T)),
    ← tensorLeftOp_star, star_star] at h
  exact h

/-- Right $L(F_\alpha)$-intertwining of `rightMulOp` and `coarseIso`. -/
theorem rightMulOp_embLM_comp_coarseIso (x : groupVonNeumannAlgebra (FreeGroup α)) :
    (rightMulOp (embLM β x)).comp (coarseIso α β) =
      (coarseIso α β).comp (coarseRightOp β (rightMulOp x)) := by
  refine clm_eq_of_inner_groupDelta_het fun w p ↦ ?_
  rcases p with ⟨gL, m, gR⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, coarseIso_groupDelta,
    rightMulOp_apply]
  have hinv : (embL α β gL * m.1 * embL α β gR)⁻¹ =
      embL α β gR⁻¹ * (midWordInv m).1 * embL α β gL⁻¹ := by
    simp [mul_inv_rev, map_inv, mul_assoc]
  rw [groupTomitaJ_groupDelta, hinv, ← coarseIso_groupDelta gR⁻¹ (midWordInv m) gL⁻¹]
  have hstar_x : star (embLM β x).1 = embLOp β (star x.1) := (embLOp_star x.1).symm
  rw [hstar_x]
  have hL := DFunLike.congr_fun (embLOp_comp_coarseIso (β := β) (star x.1))
    (groupDelta (gR⁻¹, (midWordInv m, gL⁻¹)))
  simp only [ContinuousLinearMap.comp_apply] at hL; rw [hL]
  rw [groupDelta_prod gR⁻¹ (midWordInv m, gL⁻¹), tensorLeftOp_lpTensorVec,
    groupDelta_prod gL (m, gR), groupDelta_prod m gR, coarseRightOp, tensorRightOp_lpTensorVec,
    tensorRightOp_lpTensorVec, inner_groupDelta_left, inner_groupDelta_left, groupTomitaJ_apply]
  by_cases hw : w ∈ Set.range (embL α β)
  · rcases hw with ⟨a, rfl⟩
    rw [coarseIso_apply_embL, ← map_inv, coarseIso_apply_embL, star_zero]
  · obtain ⟨⟨a, m', b⟩, hEq⟩ := (eMid α β).surjective ⟨w, hw⟩
    have hw_eq : w = embL α β a * m'.1 * embL α β b := (congrArg Subtype.val hEq).symm
    have hw_inv : w⁻¹ = embL α β b⁻¹ * (midWordInv m').1 * embL α β a⁻¹ := by
      rw [hw_eq]; simp [mul_inv_rev, map_inv, mul_assoc]
    rw [hw_inv, coarseIso_apply_mid, hw_eq, coarseIso_apply_mid]
    change star ((star x.1 (groupDelta gR⁻¹)) b⁻¹ *
        groupDelta (midWordInv m, gL⁻¹) (midWordInv m', a⁻¹)) =
      groupDelta gL a * (groupDelta m m' * (rightMulOp x (groupDelta gR)) b)
    have hRx_b : (rightMulOp x (groupDelta gR)) b =
        star ((star x.1 (groupDelta gR⁻¹)) b⁻¹) := by
      rw [rightMulOp_apply, groupTomitaJ_groupDelta, groupTomitaJ_apply]
    have hm_iff : midWordInv m' = midWordInv m ↔ m' = m :=
      ⟨fun h ↦ by simpa using congrArg midWordInv h, congrArg midWordInv⟩
    have hiff : (midWordInv m', a⁻¹) = (midWordInv m, gL⁻¹) ↔ m' = m ∧ a = gL := by
      rw [Prod.ext_iff, hm_iff, inv_inj]
    rw [hRx_b, star_mul, groupDelta_eq_single (midWordInv m, gL⁻¹), groupDelta_eq_single gL,
      groupDelta_eq_single m, lp.single_apply, lp.single_apply, lp.single_apply,
      Pi.single_apply, Pi.single_apply, Pi.single_apply]
    simp only [hiff]
    by_cases ha : a = gL <;> by_cases hm : m' = m <;> simp [ha, hm]

/-- **Right $L(F_\alpha)$-equivariance of `coarseProj`:**
$\mathrm{coarseProj} \circ R_{\iota_L(x)} = (1_{F_\alpha} \otimes 1_{\mathrm{MidWord}}
\otimes R_x) \circ \mathrm{coarseProj}$ for every $x \in L(F_\alpha)$. -/
theorem coarseProj_comp_rightMulOp_embLM (x : groupVonNeumannAlgebra (FreeGroup α)) :
    (coarseProj α β).comp (rightMulOp (embLM β x)) =
      (coarseRightOp β (rightMulOp x)).comp (coarseProj α β) := by
  have h := congrArg ContinuousLinearMap.adjoint
    (rightMulOp_embLM_comp_coarseIso (β := β) (star x))
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    ← ContinuousLinearMap.star_eq_adjoint (rightMulOp (embLM β (star x))),
    embLM_star, rightMulOp_star, star_star,
    ← ContinuousLinearMap.star_eq_adjoint (coarseRightOp β (rightMulOp (star x))),
    coarseRightOp, tensorRightOp_star, tensorRightOp_star, rightMulOp_star, star_star] at h
  exact h

end CoarseLemmas

end CoarseBimodule

end

end PaperLib.VonNeumannAlgebra
