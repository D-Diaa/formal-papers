module

public import PaperLib.ModelTheory.MultiSorted.ExistentiallyClosed

import PaperLib.ModelTheory.MultiSorted.Compactness
import PaperLib.ModelTheory.MultiSorted.QuantifierElimination
import PaperLib.ModelTheory.MultiSorted.SandwichStep

/-!
# Model Companions of Inductive Multi-Sorted Theories

This module proves Hodges's existence and characterization theorems for existentially closed
structures and model companions of inductive multi-sorted first-order theories over an arbitrary
sort type `S : Type w` (allowing empty sort carriers unconditionally), together with positive and
negative witnesses over nontrivial sort and structure carriers.

## Main declarations

- `FirstOrder.MSLanguage.MSTheory.IsInductive.exists_embedding_isExistentiallyClosed`: every model
  of an inductive theory embeds into an existentially closed model.
- `FirstOrder.MSLanguage.MSTheory.IsModelCompanion.models_iff_isExistentiallyClosed`: models of a
  model companion of an inductive theory coincide with its existentially closed models across every
  carrier universe.
- `FirstOrder.MSLanguage.MSTheory.IsInductive.exists_isModelCompanion_iff`: an inductive theory
  has a model companion iff its existentially closed models form an elementary class.
- `FirstOrder.MSLanguage.MSTheory.exists_isExistentiallyClosed`,
  `FirstOrder.MSLanguage.MSTheory.exists_isModelCompanion`,
  `FirstOrder.MSLanguage.MSTheory.exists_models_not_isExistentiallyClosed`,
  `FirstOrder.MSLanguage.MSTheory.exists_not_isModelCompanion`: positive and negative witnesses.
-/

@[expose] public section

section ModelCompanion

/- Explicit universe variables parameterize symbol, sort, variable, and carrier universes. -/
universe u v w w₁ w₂ z₁

namespace FirstOrder.MSLanguage

open Set
open scoped FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

private def transportMSEmbedding {A A' B B' : S → Type (max u v w w₁)}
    {sA : L.MSStructure A} {sA' : L.MSStructure A'}
    {sB : L.MSStructure B} {sB' : L.MSStructure B'}
    (hA : A = A') (hsA : HEq sA sA') (hB : B = B') (hsB : HEq sB sB')
    (f : @Embedding S L A B sA sB) : @Embedding S L A' B' sA' sB' := by
  subst hA; subst hB; cases hsA; cases hsB; exact f

private lemma heq_transportMSEmbedding {A A' B B' : S → Type (max u v w w₁)}
    {sA : L.MSStructure A} {sA' : L.MSStructure A'}
    {sB : L.MSStructure B} {sB' : L.MSStructure B'}
    (hA : A = A') (hsA : HEq sA sA') (hB : B = B') (hsB : HEq sB sB')
    (f : @Embedding S L A B sA sB) :
    HEq (transportMSEmbedding hA hsA hB hsB f) f := by
  subst hA; subst hB; cases hsA; cases hsB; exact HEq.rfl

private lemma comp_eq_of_heq_ms {A₁ A₂ B₁ B₂ C₁ C₂ : S → Type (max u v w w₁)}
    {sA₁ : L.MSStructure A₁} {sA₂ : L.MSStructure A₂}
    {sB₁ : L.MSStructure B₁} {sB₂ : L.MSStructure B₂}
    {sC₁ : L.MSStructure C₁} {sC₂ : L.MSStructure C₂}
    {f₁ : @Embedding S L A₁ B₁ sA₁ sB₁} {f₂ : @Embedding S L A₂ B₂ sA₂ sB₂}
    {g₁ : @Embedding S L B₁ C₁ sB₁ sC₁} {g₂ : @Embedding S L B₂ C₂ sB₂ sC₂}
    {k₁ : @Embedding S L A₁ C₁ sA₁ sC₁} {k₂ : @Embedding S L A₂ C₂ sA₂ sC₂}
    (hA : A₁ = A₂) (hsA : HEq sA₁ sA₂) (hB : B₁ = B₂) (hsB : HEq sB₁ sB₂)
    (hC : C₁ = C₂) (hsC : HEq sC₁ sC₂) (hf : HEq f₁ f₂) (hg : HEq g₁ g₂) (hk : HEq k₁ k₂)
    (h : (@Embedding.comp S L A₁ B₁ C₁ sA₁ sB₁ sC₁ g₁ f₁) = k₁) :
    (@Embedding.comp S L A₂ B₂ C₂ sA₂ sB₂ sC₂ g₂ f₂) = k₂ := by
  subst hA; subst hB; subst hC; cases hsA; cases hsB; cases hsC; cases hf; cases hg; cases hk
  exact h

private structure PartialECChain (L : MSLanguage.{u, v, w} S)
    (A : S → Type (max u v w w₁)) [L.MSStructure A]
    (J : Type (max u v w w₁)) [LinearOrder J] where
  G : J → S → Type (max u v w w₁)
  struc : ∀ j, L.MSStructure (G j)
  fromBase : ∀ j, @Embedding S L A (G j) _ (struc j)
  emb : ∀ i j, i ≤ j → @Embedding S L (G i) (G j) (struc i) (struc j)

private def IsPartialECChain (T : L.MSTheory)
    {A : S → Type (max u v w w₁)} [L.MSStructure A]
    {J : Type (max u v w w₁)} [LinearOrder J]
    (task : J → { σ : L[[A]].MSSentence // σ.IsExistential })
    (C : PartialECChain L A J) : Prop :=
  (∀ j : J, @MSTheory.Models S L (C.G j) (C.struc j) T) ∧
  (∀ j : J, C.emb j j le_rfl = @Embedding.refl S L (C.G j) (C.struc j)) ∧
  (∀ {i j k : J} (hij : i ≤ j) (hjk : j ≤ k),
    (@Embedding.comp S L (C.G i) (C.G j) (C.G k) (C.struc i) (C.struc j) (C.struc k)
      (C.emb j k hjk) (C.emb i j hij)) = C.emb i k (hij.trans hjk)) ∧
  (∀ {i j : J} (hij : i ≤ j),
    (@Embedding.comp S L A (C.G i) (C.G j) _ (C.struc i) (C.struc j)
      (C.emb i j hij) (C.fromBase i)) = C.fromBase j) ∧
  (∀ j : J,
    (∃ (K : S → Type (max u v w w₁)) (instK : L.MSStructure K),
      @MSTheory.Models S L K instK T ∧
      ∃ h : @Embedding S L (C.G j) K (C.struc j) instK,
        @MSSentence.Realize S L[[A]] K
          (@MSStructure.withConstants S L K instK A
            (@Embedding.comp S L A (C.G j) K _ (C.struc j) instK h (C.fromBase j)))
          (task j).1) →
    @MSSentence.Realize S L[[A]] (C.G j)
      (@MSStructure.withConstants S L (C.G j) (C.struc j) A (C.fromBase j)) (task j).1)

private def PartialECChain.comapOrderIso {A : S → Type (max u v w w₁)} [L.MSStructure A]
    {J J' : Type (max u v w w₁)} [LinearOrder J] [LinearOrder J']
    (C : PartialECChain L A J) (e : J' ≃o J) : PartialECChain L A J' :=
  ⟨fun j ↦ C.G (e j), fun j ↦ C.struc (e j), fun j ↦ C.fromBase (e j),
    fun i j hij ↦ C.emb (e i) (e j) (e.monotone hij)⟩

private lemma IsPartialECChain.comapOrderIso {T : L.MSTheory}
    {A : S → Type (max u v w w₁)} [L.MSStructure A]
    {J J' : Type (max u v w w₁)} [LinearOrder J] [LinearOrder J']
    {task : J → { σ : L[[A]].MSSentence // σ.IsExistential }}
    {C : PartialECChain L A J} (hC : IsPartialECChain T task C) (e : J' ≃o J) :
    IsPartialECChain T (task ∘ e) (C.comapOrderIso e) :=
  ⟨fun j ↦ hC.1 (e j), fun j ↦ hC.2.1 (e j),
   fun hij hjk ↦ hC.2.2.1 (e.monotone hij) (e.monotone hjk),
   fun hij ↦ hC.2.2.2.1 (e.monotone hij),
   fun j ↦ hC.2.2.2.2 (e j)⟩

private lemma IsPartialECChain.isMSDirectedSystem {T : L.MSTheory}
    {A : S → Type (max u v w w₁)} [L.MSStructure A]
    {J : Type (max u v w w₁)} [LinearOrder J]
    {task : J → { σ : L[[A]].MSSentence // σ.IsExistential }}
    {C : PartialECChain L A J} (hC : IsPartialECChain T task C) :
    @IsMSDirectedSystem S L J _ C.G C.struc C.emb := by
  let _ : ∀ j, L.MSStructure (C.G j) := C.struc
  refine ⟨fun i hii s x ↦ ?_, fun i j k hij hjk s x ↦ ?_⟩
  · have heq : C.emb i i hii = Embedding.refl L (C.G i) := hC.2.1 i
    rw [heq]; rfl
  · rw [← Embedding.comp_apply, hC.2.2.1 hij hjk]

private noncomputable def iicOrderIsoWithTopIioMC {ι : Type*} [LinearOrder ι] (i₀ : ι) :
    ↥(Set.Iic i₀) ≃o WithTop ↥(Set.Iio i₀) where
  toFun x :=
    @dite (WithTop ↥(Set.Iio i₀)) (x.1 < i₀) (Classical.propDecidable _)
      (fun hx ↦ ((⟨x.1, hx⟩ : ↥(Set.Iio i₀)) : WithTop ↥(Set.Iio i₀))) (fun _ ↦ ⊤)
  invFun u := match u with | none => ⟨i₀, le_rfl⟩ | some x => ⟨x.1, x.2.le⟩
  left_inv x := by
    dsimp only; split_ifs with hx; · rfl
    ext; exact le_antisymm (le_of_not_gt hx) x.2
  right_inv
    | none => by dsimp only; split_ifs with hx; exacts [False.elim (lt_irrefl i₀ hx), rfl]
    | some x => by dsimp only; split_ifs with hx; exacts [rfl, False.elim (hx x.2)]
  map_rel_iff' {x y} := by
    dsimp only [_root_.Equiv.coe_fn_mk]
    split_ifs with hx hy hy
    · exact WithTop.coe_le_coe
    · exact ⟨fun _ ↦ hx.le.trans (le_of_not_gt hy), fun _ ↦ le_top⟩
    · exact ⟨fun h ↦ False.elim (WithTop.not_top_le_coe (Subtype.mk y.1 hy) h),
        fun h ↦ False.elim (not_le_of_gt (hy.trans_le (le_of_not_gt hx)) h)⟩
    · have hxeq : x.1 = i₀ := le_antisymm x.2 (le_of_not_gt hx)
      have hyeq : y.1 = i₀ := le_antisymm y.2 (le_of_not_gt hy)
      exact ⟨fun _ ↦ Subtype.mk_le_mk.mpr (hxeq.trans hyeq.symm).le, fun _ ↦ le_rfl⟩

private lemma iicOrderIsoWithTopIioMC_of_lt {ι : Type*} [LinearOrder ι] (i₀ : ι)
    (x : ↥(Set.Iio i₀)) : iicOrderIsoWithTopIioMC i₀ ⟨x.1, x.2.le⟩ = some x :=
  (iicOrderIsoWithTopIioMC i₀).apply_symm_apply (some x)

private lemma iicOrderIsoWithTopIioMC_self {ι : Type*} [LinearOrder ι] (i₀ : ι) :
    iicOrderIsoWithTopIioMC i₀ ⟨i₀, le_rfl⟩ = none :=
  (iicOrderIsoWithTopIioMC i₀).apply_symm_apply none

private lemma heq_emb_of_eq_mc {A : S → Type (max u v w w₁)} [L.MSStructure A]
    {W : Type (max u v w w₁)} [LinearOrder W] (C : PartialECChain L A W)
    {u₁ u₂ v₁ v₂ : W} (hu : u₁ = u₂) (hv : v₁ = v₂) (h₁ : u₁ ≤ v₁) (h₂ : u₂ ≤ v₂) :
    HEq (C.emb u₁ v₁ h₁) (C.emb u₂ v₂ h₂) := by
  subst hu; subst hv; rfl

private lemma snocTop_partialECChain {T : L.MSTheory} (hInd : T.IsInductive)
    {A : S → Type (max u v w w₁)} [instA : L.MSStructure A] (hA : A ⊨ T)
    {J : Type (max u v w w₁)} [LinearOrder J]
    (task : WithTop J → { σ : L[[A]].MSSentence // σ.IsExistential })
    (C : PartialECChain L A J) (hC : IsPartialECChain T (fun x : J ↦ task (some x)) C) :
    ∃ C' : PartialECChain L A (WithTop J), IsPartialECChain T task C' ∧
      (∀ x : J, C'.G (some x) = C.G x) ∧
      (∀ x : J, HEq (C'.struc (some x)) (C.struc x)) ∧
      (∀ x : J, HEq (C'.fromBase (some x)) (C.fromBase x)) ∧
      (∀ (x y : J) (hxy : x ≤ y),
        HEq (C'.emb (some x) (some y) (WithTop.coe_le_coe.mpr hxy)) (C.emb x y hxy)) := by
  classical
  have hPre_ex : ∃ (Pre : S → Type (max u v w w₁)) (sPre : L.MSStructure Pre)
      (_ : @MSTheory.Models S L Pre sPre T)
      (bPre : @Embedding S L A Pre instA sPre)
      (intoPre : ∀ x : J, @Embedding S L (C.G x) Pre (C.struc x) sPre),
      (∀ {x y : J} (hxy : x ≤ y),
        (@Embedding.comp S L (C.G x) (C.G y) Pre (C.struc x) (C.struc y) sPre
          (intoPre y) (C.emb x y hxy)) = intoPre x) ∧
      (∀ x : J,
        (@Embedding.comp S L A (C.G x) Pre instA (C.struc x) sPre
          (intoPre x) (C.fromBase x)) = bPre) := by
    by_cases hne : Nonempty J
    · let _ : ∀ j : J, L.MSStructure (C.G j) := C.struc
      have hdir := hC.isMSDirectedSystem
      let Pre := MSDirectLimit C.G C.emb hdir
      have hPreT : Pre ⊨ T := hInd.models_msDirectLimit C.G C.emb hdir hC.1
      let x₀ : J := Classical.arbitrary J
      let intoPre : ∀ x : J, C.G x ↪[L] Pre := fun x ↦ MSDirectLimit.of hdir x
      let bPre : A ↪[L] Pre := (intoPre x₀).comp (C.fromBase x₀)
      have hinto : ∀ {x y : J} (hxy : x ≤ y), (intoPre y).comp (C.emb x y hxy) = intoPre x := by
        intro x y hxy; ext s z; exact MSDirectLimit.ofStage_map hdir hxy s z
      refine ⟨Pre, inferInstance, hPreT, bPre, intoPre, hinto, fun x ↦ ?_⟩
      rcases le_total x x₀ with hxx₀ | hx₀x
      · dsimp only [bPre]; rw [← hC.2.2.2.1 hxx₀, ← Embedding.comp_assoc, hinto hxx₀]
      · dsimp only [bPre]; rw [← hC.2.2.2.1 hx₀x, ← Embedding.comp_assoc, hinto hx₀x]
    · exact ⟨A, instA, hA, Embedding.refl L A, fun x ↦ False.elim (hne ⟨x⟩),
        fun {x _} _ ↦ False.elim (hne ⟨x⟩), fun x ↦ False.elim (hne ⟨x⟩)⟩
  obtain ⟨Pre, sPre, hPreT, bPre, intoPre, hinto_comp, hinto_base⟩ := hPre_ex
  have hTop_ex : ∃ (Top : S → Type (max u v w w₁)) (sTop : L.MSStructure Top)
      (_ : @MSTheory.Models S L Top sTop T)
      (eStep : @Embedding S L Pre Top sPre sTop),
      (∃ (K : S → Type (max u v w w₁)) (instK : L.MSStructure K),
        @MSTheory.Models S L K instK T ∧
        ∃ h : @Embedding S L Top K sTop instK,
          @MSSentence.Realize S L[[A]] K
            (@MSStructure.withConstants S L K instK A
              (@Embedding.comp S L A Top K instA sTop instK h
                (@Embedding.comp S L A Pre Top instA sPre sTop eStep bPre)))
            (task none).1) →
      @MSSentence.Realize S L[[A]] Top
        (@MSStructure.withConstants S L Top sTop A
          (@Embedding.comp S L A Pre Top instA sPre sTop eStep bPre)) (task none).1 := by
    by_cases hex : ∃ (K : S → Type (max u v w w₁)) (instK : L.MSStructure K),
        @MSTheory.Models S L K instK T ∧
        ∃ h : @Embedding S L Pre K sPre instK,
          @MSSentence.Realize S L[[A]] K
            (@MSStructure.withConstants S L K instK A
              (@Embedding.comp S L A Pre K instA sPre instK h bPre)) (task none).1
    · obtain ⟨Top, sTop, hTopT, eStep, hreal⟩ := hex
      exact ⟨Top, sTop, hTopT, eStep, fun _ ↦ hreal⟩
    · refine ⟨Pre, sPre, hPreT, @Embedding.refl S L Pre sPre, fun ⟨K, instK, hKT, h, hr⟩ ↦ ?_⟩
      let _ := sPre; let _ := instK
      have hcomp_id : h.comp ((Embedding.refl L Pre).comp bPre) = h.comp bPre := by ext; rfl
      rw [hcomp_id] at hr
      exact False.elim (hex ⟨K, instK, hKT, h, hr⟩)
  obtain ⟨Top, sTop, hTopT, eStep, hTop_real⟩ := hTop_ex
  let _ := sPre; let _ := sTop
  let bTop : A ↪[L] Top := eStep.comp bPre
  let iTop : ∀ x : J, @Embedding S L (C.G x) Top (C.struc x) sTop := fun x ↦
    @Embedding.comp S L (C.G x) Pre Top (C.struc x) sPre sTop eStep (intoPre x)
  let C' : PartialECChain L A (WithTop J) :=
    ⟨fun | none => Top | some x => C.G x, fun | none => sTop | some x => C.struc x,
     fun | none => bTop | some x => C.fromBase x, fun u v huv ↦ match u, v, huv with
       | some x, some y, hxy => C.emb x y (WithTop.coe_le_coe.mp hxy) | some x, none, _ => iTop x
       | none, none, _ => @Embedding.refl S L Top sTop
       | none, some y, h => False.elim (WithTop.not_top_le_coe y h)⟩
  refine ⟨C', ⟨fun | none => hTopT | some x => hC.1 x,
    fun | none => rfl | some x => hC.2.1 x, ?_, ?_,
    fun | none => hTop_real | some x => hC.2.2.2.2 x⟩,
    fun _ ↦ rfl, fun _ ↦ HEq.rfl, fun _ ↦ HEq.rfl, fun _ _ _ ↦ HEq.rfl⟩
  · intro i j k hij hjk
    match i, j, k, hij, hjk with
    | some x, some y, some z, hij, hjk =>
      exact hC.2.2.1 (WithTop.coe_le_coe.mp hij) (WithTop.coe_le_coe.mp hjk)
    | some x, some y, none, hij, _ =>
      let _ := C.struc x; let _ := C.struc y
      dsimp only [C', iTop]; rw [Embedding.comp_assoc, hinto_comp (WithTop.coe_le_coe.mp hij)]
    | some x, none, none, _, _ => let _ := C.struc x; ext s z; rfl
    | none, none, none, _, _ => ext s z; rfl
    | none, some y, _, hij, _ => exact False.elim (WithTop.not_top_le_coe y hij)
    | _, none, some z, _, hjk => exact False.elim (WithTop.not_top_le_coe z hjk)
  · intro i j hij
    match i, j, hij with
    | some x, some y, hij => exact hC.2.2.2.1 (WithTop.coe_le_coe.mp hij)
    | some x, none, _ =>
      let _ := C.struc x
      dsimp only [C', iTop, bTop]; rw [Embedding.comp_assoc, hinto_base x]
    | none, none, _ => ext s z; rfl
    | none, some y, hij => exact False.elim (WithTop.not_top_le_coe y hij)

private abbrev PartialECEntry (T : L.MSTheory)
    (A : S → Type (max u v w w₁)) [L.MSStructure A]
    (I : Type (max u v w w₁)) [LinearOrder I]
    (task : I → { σ : L[[A]].MSSentence // σ.IsExistential }) :=
  Σ D : { D : Set I // IsLowerSet D },
    { C : PartialECChain L A ↥D.1 // IsPartialECChain T (task ∘ Subtype.val) C }

private def PartialECExtRel {T : L.MSTheory}
    {A : S → Type (max u v w w₁)} [L.MSStructure A]
    {I : Type (max u v w w₁)} [LinearOrder I]
    {task : I → { σ : L[[A]].MSSentence // σ.IsExistential }}
    (P Q : PartialECEntry T A I task) : Prop :=
  ∃ hsub : P.1.1 ⊆ Q.1.1,
    (∀ (i : I) (hi : i ∈ P.1.1), P.2.1.G ⟨i, hi⟩ = Q.2.1.G ⟨i, hsub hi⟩) ∧
    (∀ (i : I) (hi : i ∈ P.1.1), HEq (P.2.1.struc ⟨i, hi⟩) (Q.2.1.struc ⟨i, hsub hi⟩)) ∧
    (∀ (i : I) (hi : i ∈ P.1.1),
      HEq (P.2.1.fromBase ⟨i, hi⟩) (Q.2.1.fromBase ⟨i, hsub hi⟩)) ∧
    (∀ (i j : I) (hi : i ∈ P.1.1) (hj : j ∈ P.1.1) (hij : i ≤ j),
      HEq (P.2.1.emb ⟨i, hi⟩ ⟨j, hj⟩ hij) (Q.2.1.emb ⟨i, hsub hi⟩ ⟨j, hsub hj⟩ hij))

private lemma exists_maximal_partialECEntry {T : L.MSTheory}
    {A : S → Type (max u v w w₁)} [L.MSStructure A]
    {I : Type (max u v w w₁)} [LinearOrder I]
    {task : I → { σ : L[[A]].MSSentence // σ.IsExistential }} :
    ∃ P_max : PartialECEntry T A I task,
      ∀ Q : PartialECEntry T A I task, PartialECExtRel P_max Q → PartialECExtRel Q P_max := by
  classical
  have hrel_refl : ∀ P : PartialECEntry T A I task, PartialECExtRel P P := fun _ ↦
    ⟨Subset.rfl, fun _ _ ↦ rfl, fun _ _ ↦ HEq.rfl, fun _ _ ↦ HEq.rfl, fun _ _ _ _ _ ↦ HEq.rfl⟩
  have hrel_trans : ∀ {P Q R : PartialECEntry T A I task},
      PartialECExtRel P Q → PartialECExtRel Q R → PartialECExtRel P R :=
    fun ⟨hPQ, hGPQ, hsPQ, hbPQ, hePQ⟩ ⟨hQR, hGQR, hsQR, hbQR, heQR⟩ ↦
      ⟨hPQ.trans hQR, fun i hi ↦ (hGPQ i hi).trans (hGQR i (hPQ hi)),
       fun i hi ↦ (hsPQ i hi).trans (hsQR i (hPQ hi)),
       fun i hi ↦ (hbPQ i hi).trans (hbQR i (hPQ hi)),
       fun i j hi hj hij ↦ (hePQ i j hi hj hij).trans (heQR i j (hPQ hi) (hPQ hj) hij)⟩
  refine exists_maximal_of_chains_bounded (fun c hc ↦ ?_) @hrel_trans
  have htot : ∀ {P Q}, P ∈ c → Q ∈ c → PartialECExtRel P Q ∨ PartialECExtRel Q P :=
    fun {P Q} hP hQ ↦ if hPQ : P = Q then Or.inl (hPQ ▸ hrel_refl P) else hc hP hQ hPQ
  let D_ub : Set I := ⋃ P ∈ c, P.1.1
  have hD_ub : IsLowerSet D_ub := fun i j hij hi ↦ by
    rcases mem_iUnion₂.mp hi with ⟨P, hPc, hiP⟩
    exact mem_iUnion₂.mpr ⟨P, hPc, P.1.2 hij hiP⟩
  have hex : ∀ x : ↥D_ub, ∃ P : PartialECEntry T A I task, P ∈ c ∧ x.1 ∈ P.1.1 := fun x ↦ by
    rcases mem_iUnion₂.mp x.2 with ⟨P, hPc, hxP⟩; exact ⟨P, hPc, hxP⟩
  let wit : ↥D_ub → PartialECEntry T A I task := fun x ↦ Classical.choose (hex x)
  have hwit_c : ∀ x : ↥D_ub, wit x ∈ c := fun x ↦ (Classical.choose_spec (hex x)).1
  have hwit_mem : ∀ x : ↥D_ub, x.1 ∈ (wit x).1.1 := fun x ↦ (Classical.choose_spec (hex x)).2
  have hG_xy : ∀ (x y : ↥D_ub) (hxy : x ≤ y),
      (wit y).2.1.G ⟨x.1, (wit y).1.2 hxy (hwit_mem y)⟩ =
        (wit x).2.1.G ⟨x.1, hwit_mem x⟩ := fun x y hxy ↦ by
    rcases htot (hwit_c y) (hwit_c x) with ⟨_, hG, -, -, -⟩ | ⟨_, hG, -, -, -⟩
    · exact hG x.1 ((wit y).1.2 hxy (hwit_mem y))
    · exact (hG x.1 (hwit_mem x)).symm
  have hs_xy : ∀ (x y : ↥D_ub) (hxy : x ≤ y),
      HEq ((wit y).2.1.struc ⟨x.1, (wit y).1.2 hxy (hwit_mem y)⟩)
        ((wit x).2.1.struc ⟨x.1, hwit_mem x⟩) := fun x y hxy ↦ by
    rcases htot (hwit_c y) (hwit_c x) with ⟨_, _, hs, -, -⟩ | ⟨_, _, hs, -, -⟩
    · exact hs x.1 ((wit y).1.2 hxy (hwit_mem y))
    · exact (hs x.1 (hwit_mem x)).symm
  let C_ub : PartialECChain L A ↥D_ub :=
    ⟨fun x ↦ (wit x).2.1.G ⟨x.1, hwit_mem x⟩, fun x ↦ (wit x).2.1.struc ⟨x.1, hwit_mem x⟩,
     fun x ↦ (wit x).2.1.fromBase ⟨x.1, hwit_mem x⟩, fun x y hxy ↦
       transportMSEmbedding (hG_xy x y hxy) (hs_xy x y hxy) rfl HEq.rfl
         ((wit y).2.1.emb ⟨x.1, (wit y).1.2 hxy (hwit_mem y)⟩ ⟨y.1, hwit_mem y⟩ hxy)⟩
  have hagree : ∀ (P : PartialECEntry T A I task) (_ : P ∈ c) (x : ↥D_ub) (hxP : x.1 ∈ P.1.1),
      P.2.1.G ⟨x.1, hxP⟩ = C_ub.G x ∧ HEq (P.2.1.struc ⟨x.1, hxP⟩) (C_ub.struc x) ∧
      HEq (P.2.1.fromBase ⟨x.1, hxP⟩) (C_ub.fromBase x) := fun P hPc x hxP ↦ by
    rcases htot hPc (hwit_c x) with ⟨_, hG, hs, hb, -⟩ | ⟨_, hG, hs, hb, -⟩
    · exact ⟨hG x.1 hxP, hs x.1 hxP, hb x.1 hxP⟩
    · exact ⟨(hG x.1 (hwit_mem x)).symm, (hs x.1 (hwit_mem x)).symm, (hb x.1 (hwit_mem x)).symm⟩
  have hemb_heq : ∀ (P : PartialECEntry T A I task) (_ : P ∈ c) (x y : ↥D_ub)
      (hxP : x.1 ∈ P.1.1) (hyP : y.1 ∈ P.1.1) (hxy : x ≤ y),
      HEq (P.2.1.emb ⟨x.1, hxP⟩ ⟨y.1, hyP⟩ hxy) (C_ub.emb x y hxy) :=
    fun P hPc x y hxP hyP hxy ↦ by
      have htr : HEq (C_ub.emb x y hxy)
          ((wit y).2.1.emb ⟨x.1, (wit y).1.2 hxy (hwit_mem y)⟩ ⟨y.1, hwit_mem y⟩ hxy) := by
        dsimp only [C_ub]
        exact heq_transportMSEmbedding (hG_xy x y hxy) (hs_xy x y hxy) rfl HEq.rfl _
      rcases htot hPc (hwit_c y) with ⟨_, _, _, _, he⟩ | ⟨_, _, _, _, he⟩
      · exact (he x.1 y.1 hxP hyP hxy).trans htr.symm
      · exact (he x.1 y.1 ((wit y).1.2 hxy (hwit_mem y)) (hwit_mem y) hxy).symm.trans htr.symm
  have hvalid_ub : IsPartialECChain T (task ∘ Subtype.val) C_ub :=
    ⟨fun x ↦ (wit x).2.2.1 ⟨x.1, hwit_mem x⟩,
     fun x ↦
       (eq_of_heq (hemb_heq (wit x) (hwit_c x) x x (hwit_mem x) (hwit_mem x) le_rfl)).symm.trans
         ((wit x).2.2.2.1 ⟨x.1, hwit_mem x⟩),
     fun {x y z} hxy hyz ↦ by
       let P := wit z; have hPc := hwit_c z; have hzP := hwit_mem z
       have hyP : y.1 ∈ P.1.1 := P.1.2 hyz hzP; have hxP : x.1 ∈ P.1.1 := P.1.2 hxy hyP
       exact comp_eq_of_heq_ms
         (hagree P hPc x hxP).1 (hagree P hPc x hxP).2.1
         (hagree P hPc y hyP).1 (hagree P hPc y hyP).2.1
         (hagree P hPc z hzP).1 (hagree P hPc z hzP).2.1
         (hemb_heq P hPc x y hxP hyP hxy) (hemb_heq P hPc y z hyP hzP hyz)
         (hemb_heq P hPc x z hxP hzP (hxy.trans hyz)) (P.2.2.2.2.1 hxy hyz),
     fun {x y} hxy ↦ by
       let P := wit y; have hPc := hwit_c y; have hyP := hwit_mem y
       have hxP : x.1 ∈ P.1.1 := P.1.2 hxy hyP
       exact comp_eq_of_heq_ms rfl HEq.rfl
         (hagree P hPc x hxP).1 (hagree P hPc x hxP).2.1
         (hagree P hPc y hyP).1 (hagree P hPc y hyP).2.1
         (hagree P hPc x hxP).2.2 (hemb_heq P hPc x y hxP hyP hxy)
         (hagree P hPc y hyP).2.2 (P.2.2.2.2.2.1 hxy),
     fun x hex_x ↦ (wit x).2.2.2.2.2.2 ⟨x.1, hwit_mem x⟩ hex_x⟩
  have hsub_ub : ∀ P ∈ c, P.1.1 ⊆ D_ub := fun P hPc i hi ↦ mem_iUnion₂.mpr ⟨P, hPc, hi⟩
  exact ⟨⟨⟨D_ub, hD_ub⟩, ⟨C_ub, hvalid_ub⟩⟩, fun P hPc ↦ ⟨hsub_ub P hPc,
    fun i hi ↦ (hagree P hPc ⟨i, hsub_ub P hPc hi⟩ hi).1,
    fun i hi ↦ (hagree P hPc ⟨i, hsub_ub P hPc hi⟩ hi).2.1,
    fun i hi ↦ (hagree P hPc ⟨i, hsub_ub P hPc hi⟩ hi).2.2,
    fun i j hi hj hij ↦ hemb_heq P hPc ⟨i, _⟩ ⟨j, _⟩ hi hj hij⟩⟩

/-- One-pass existential closure extension: given an inductive theory `T` and a model
`A : S → Type (max u v w w₁)` of `T`, constructs an extension `f : A ↪[L] B` with `B ⊨ T` in
`Type (max u v w w₁)` that realizes every existential `L[[A]]`-sentence consistent with any
`T`-extension of `B`. -/
private theorem exists_ec_pass {T : L.MSTheory} (hInd : T.IsInductive)
    (A : S → Type (max u v w w₁)) [instA : L.MSStructure A] (hA : A ⊨ T) :
    ∃ (B : S → Type (max u v w w₁)) (instB : L.MSStructure B)
      (f : @Embedding S L A B instA instB),
      @MSTheory.Models S L B instB T ∧
      ∀ (σ : L[[A]].MSSentence), σ.IsExistential →
        (∃ (K : S → Type (max u v w w₁)) (instK : L.MSStructure K),
          @MSTheory.Models S L K instK T ∧
          ∃ h : @Embedding S L B K instB instK,
            @MSSentence.Realize S L[[A]] K
              (@MSStructure.withConstants S L K instK A
                (@Embedding.comp S L A B K instA instB instK h f)) σ) →
        @MSSentence.Realize S L[[A]] B (@MSStructure.withConstants S L B instB A f) σ := by
  classical
  let I : Type (max u v w w₁) := { σ : L[[A]].MSSentence // σ.IsExistential }
  let linI : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let _ := linI
  have hwfI : WellFounded ((· < ·) : I → I → Prop) :=
    (inferInstance : IsWellOrder I WellOrderingRel).wf
  obtain ⟨P_max, hmax⟩ := exists_maximal_partialECEntry (T := T) (A := A) (I := I) (task := id)
  have hfull : P_max.1.1 = Set.univ := by
    by_contra hne_univ
    have hcompl_ne : P_max.1.1ᶜ.Nonempty := nonempty_compl.mpr hne_univ
    let i₀ : I := hwfI.min P_max.1.1ᶜ hcompl_ne
    have hi₀_not : i₀ ∉ P_max.1.1 := hwfI.min_mem P_max.1.1ᶜ hcompl_ne
    have hD_eq : P_max.1.1 = Set.Iio i₀ := by
      ext j
      refine ⟨fun hj ↦ lt_of_le_of_ne (le_of_not_gt fun hlt ↦ hi₀_not (P_max.1.2 hlt.le hj))
          (fun heq ↦ hi₀_not (heq ▸ hj)),
        fun hj ↦ by_contra fun hj_not ↦ hwfI.not_lt_min P_max.1.1ᶜ hj_not hj⟩
    have hlt_of_mem : ∀ {j : I}, j ∈ P_max.1.1 → j < i₀ :=
      fun hj ↦ (Set.ext_iff.mp hD_eq _).mp hj
    let iso_dom : ↥(Set.Iio i₀) ≃o ↥P_max.1.1 :=
      ⟨⟨fun x ↦ ⟨x.1, (Set.ext_iff.mp hD_eq x.1).mpr x.2⟩,
        fun x ↦ ⟨x.1, hlt_of_mem x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
    let C₀ := P_max.2.1.comapOrderIso iso_dom
    have hC₀ : IsPartialECChain T (fun x : ↥(Set.Iio i₀) ↦ x.1) C₀ :=
      P_max.2.2.comapOrderIso iso_dom
    let taskTop : WithTop ↥(Set.Iio i₀) → I := fun u ↦
      match u with | none => i₀ | some x => x.1
    obtain ⟨C_top, hC_top, hG_top, hs_top, hb_top, he_top⟩ :=
      snocTop_partialECChain hInd hA taskTop C₀ hC₀
    let iso_iic := iicOrderIsoWithTopIioMC i₀
    let C_ext := C_top.comapOrderIso iso_iic
    have htask_iic : taskTop ∘ iso_iic = id ∘ Subtype.val := by
      funext x
      rcases lt_or_eq_of_le (Set.mem_Iic.mp x.2) with hx | hxeq
      · have heq : x = ⟨x.1, Set.mem_Iic.mpr hx.le⟩ := rfl
        rw [Function.comp_apply, heq, iicOrderIsoWithTopIioMC_of_lt i₀ ⟨x.1, hx⟩]; rfl
      · have heq : x = ⟨i₀, Set.mem_Iic.mpr le_rfl⟩ := Subtype.ext hxeq
        rw [Function.comp_apply, heq, iicOrderIsoWithTopIioMC_self i₀]; rfl
    have hC_ext : IsPartialECChain T (id ∘ Subtype.val) C_ext := by
      rw [← htask_iic]; exact hC_top.comapOrderIso iso_iic
    let P_ext : PartialECEntry T A I id := ⟨⟨Set.Iic i₀, IsLowerSet.Iic i₀⟩, ⟨C_ext, hC_ext⟩⟩
    have hsub_ext : P_max.1.1 ⊆ Set.Iic i₀ := fun j hj ↦ (hlt_of_mem hj).le
    have hiso_lt : ∀ (j : I) (hj : j ∈ P_max.1.1),
        iso_iic ⟨j, hsub_ext hj⟩ = some ⟨j, hlt_of_mem hj⟩ :=
      fun j hj ↦ iicOrderIsoWithTopIioMC_of_lt i₀ ⟨j, hlt_of_mem hj⟩
    have hrel_ext : PartialECExtRel P_max P_ext := by
      refine ⟨hsub_ext, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, fun j k hj hk hjk ↦ ?_⟩
      · dsimp only [P_ext, C_ext, PartialECChain.comapOrderIso]
        rw [hiso_lt j hj, hG_top]; rfl
      · dsimp only [P_ext, C_ext, PartialECChain.comapOrderIso]
        have h1 : HEq (C_top.struc (iso_iic ⟨j, hsub_ext hj⟩))
            (C_top.struc (some ⟨j, hlt_of_mem hj⟩)) := by rw [hiso_lt j hj]
        exact (hs_top ⟨j, hlt_of_mem hj⟩).symm.trans h1.symm
      · dsimp only [P_ext, C_ext, PartialECChain.comapOrderIso]
        have h1 : HEq (C_top.fromBase (iso_iic ⟨j, hsub_ext hj⟩))
            (C_top.fromBase (some ⟨j, hlt_of_mem hj⟩)) := by rw [hiso_lt j hj]
        exact (hb_top ⟨j, hlt_of_mem hj⟩).symm.trans h1.symm
      · dsimp only [P_ext, C_ext, PartialECChain.comapOrderIso]
        have h1 := heq_emb_of_eq_mc C_top (hiso_lt j hj) (hiso_lt k hk)
          (iso_iic.monotone hjk) (WithTop.coe_le_coe.mpr hjk)
        exact (he_top ⟨j, hlt_of_mem hj⟩ ⟨k, hlt_of_mem hk⟩ hjk).symm.trans h1.symm
    obtain ⟨hback, -, -, -, -⟩ := hmax P_ext hrel_ext
    exact hi₀_not (hback (le_rfl : i₀ ≤ i₀))
  let iso_univ : I ≃o ↥P_max.1.1 :=
    ⟨⟨fun x ↦ ⟨x, hfull.symm ▸ Set.mem_univ x⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, Iff.rfl⟩
  let C_full := P_max.2.1.comapOrderIso iso_univ
  have hC_full : IsPartialECChain T id C_full := P_max.2.2.comapOrderIso iso_univ
  let _ : ∀ i : I, L.MSStructure (C_full.G i) := C_full.struc
  have hdir := hC_full.isMSDirectedSystem
  have _ : Nonempty I := ⟨⟨⊤, .top⟩⟩
  let B := MSDirectLimit C_full.G C_full.emb hdir
  have hBT : B ⊨ T := hInd.models_msDirectLimit C_full.G C_full.emb hdir hC_full.1
  let i_top : I := ⟨⊤, .top⟩
  let f : A ↪[L] B := (MSDirectLimit.of hdir i_top).comp (C_full.fromBase i_top)
  have hf_eq : ∀ i : I, (MSDirectLimit.of hdir i).comp (C_full.fromBase i) = f := by
    intro i
    have hcomp : ∀ {x y : I} (hxy : x ≤ y),
        (MSDirectLimit.of hdir y).comp (C_full.emb x y hxy) = MSDirectLimit.of hdir x := by
      intro x y hxy; ext s z; exact MSDirectLimit.ofStage_map hdir hxy s z
    rcases le_total i i_top with hi | hi
    · dsimp only [f]; rw [← hC_full.2.2.2.1 hi, ← Embedding.comp_assoc, hcomp hi]
    · dsimp only [f]; rw [← hC_full.2.2.2.1 hi, ← Embedding.comp_assoc, hcomp hi]
  refine ⟨B, inferInstance, f, hBT, fun σ hσ ⟨K, instK, hKT, h, hrK⟩ ↦ ?_⟩
  let idx : I := ⟨σ, hσ⟩
  have hrK' : @MSSentence.Realize S L[[A]] K
      (@MSStructure.withConstants S L K instK A
        ((h.comp (MSDirectLimit.of hdir idx)).comp (C_full.fromBase idx))) σ := by
    have heq_p : (h.comp (MSDirectLimit.of hdir idx)).comp (C_full.fromBase idx) = h.comp f := by
      rw [Embedding.comp_assoc, hf_eq idx]
    rwa [heq_p]
  have hr_idx : @MSSentence.Realize S L[[A]] (C_full.G idx)
      (@MSStructure.withConstants S L (C_full.G idx) (C_full.struc idx) A
        (C_full.fromBase idx)) σ :=
    hC_full.2.2.2.2 idx ⟨K, instK, hKT, h.comp (MSDirectLimit.of hdir idx), hrK'⟩
  rw [← MSSentence.realize_constantsVarsEquiv (L := L) (C_full.fromBase idx) σ] at hr_idx
  rw [← hf_eq idx, ← MSSentence.realize_constantsVarsEquiv (L := L) _ σ]
  have hσ_cv_E : (MSSentence.constantsVarsEquiv σ).IsExistential :=
    hσ.constantsVarsEquiv.mapVars _
  have hpush := (MSDirectLimit.of hdir idx).realize_of_isExistential hσ_cv_E
    (C_full.fromBase idx) BVar.elimNil hr_idx
  rwa [BVar.eq_elimNil (fun ⦃s⦄ u ↦ MSDirectLimit.of hdir idx s (BVar.elimNil u))] at hpush

/-- **Existence of Existentially Closed Extensions**: every model `M : S → Type w₁` of an inductive
multi-sorted theory `T : L.MSTheory` (in any carrier universe `w₁`) embeds into an existentially
closed model `N` of `T` in `Type (max u v w w₁)`. -/
theorem MSTheory.IsInductive.exists_embedding_isExistentiallyClosed {T : L.MSTheory}
    (hInd : T.IsInductive) (M : S → Type w₁) [instM : L.MSStructure M] (hM : M ⊨ T) :
    ∃ (N : S → Type (max u v w w₁)) (instN : L.MSStructure N),
      @MSTheory.IsExistentiallyClosed S L T N instN ∧
        Nonempty (@Embedding S L M N instM instN) := by
  classical
  let M_up : S → Type (max u v w w₁) := fun s ↦ ULift.{max u v w} (M s)
  let e_up : ∀ s, M s ≃ M_up s := fun _ ↦ _root_.Equiv.ulift.symm
  let instM_up : L.MSStructure M_up := Equiv.inducedStructure (L := L) e_up
  let iso_up : @Equiv S L M M_up instM instM_up := Equiv.ofEquiv e_up
  have hM_up : @MSTheory.Models S L M_up instM_up T :=
    fun φ hφ ↦ (iso_up.realize_sentence φ).mp (hM φ hφ)
  choose nextB nextInst nextF nextMod nextRefl using
    fun p : (Σ (A : S → Type (max u v w w₁)) (instA : L.MSStructure A),
        PLift (@MSTheory.Models S L A instA T)) ↦
      @exists_ec_pass S L T hInd p.1 p.2.1 p.2.2.down
  let seq : ℕ → Σ (A : S → Type (max u v w w₁)) (instA : L.MSStructure A),
      PLift (@MSTheory.Models S L A instA T) :=
    Nat.rec ⟨M_up, instM_up, ⟨hM_up⟩⟩ fun _ p ↦ ⟨nextB p, nextInst p, ⟨nextMod p⟩⟩
  let G : ℕ → S → Type (max u v w w₁) := fun n ↦ (seq n).1
  let instG : ∀ n, L.MSStructure (G n) := fun n ↦ (seq n).2.1
  let step : ∀ n : ℕ, @Embedding S L (G n) (G (n + 1)) (instG n) (instG (n + 1)) :=
    fun n ↦ nextF (seq n)
  have hf := @isMSDirectedSystem_natChainEmbedding S L G instG step
  let _ : ∀ n, L.MSStructure (G n) := instG
  let N := MSDirectLimit G (natChainEmbedding step) hf
  have hNT : N ⊨ T := hInd.models_msDirectLimit G (natChainEmbedding step) hf
    (fun n ↦ (seq n).2.2.down)
  refine ⟨N, inferInstance, MSTheory.isExistentiallyClosed_iff.mpr
      ⟨hNT, fun K _ hKT f Δ ψ hψ v hK_ψ ↦ ?_⟩,
    ⟨(MSDirectLimit.of hf 0).comp iso_up.toEmbedding⟩⟩
  have hv_stage : ∀ p : Σ s, BVar Δ s, ∃ (n : ℕ) (x : G n p.1),
      MSDirectLimit.of hf n p.1 x = v p.1 p.2 :=
    fun p ↦ MSDirectLimit.exists_ofStage hf p.1 (v p.1 p.2)
  choose ns xs_st hxs_st using hv_stage
  let n₀ : ℕ := (Finset.univ : Finset (Fin Δ.length)).sup fun i ↦ ns (BVar.finToSigma Δ i)
  have hle_n₀ : ∀ (s : S) (u : BVar Δ s), ns ⟨s, u⟩ ≤ n₀ := fun s u ↦ by
    have heq := (BVar.sigmaEquivFin Δ).left_inv ⟨s, u⟩
    rw [← heq]
    exact Finset.le_sup (f := fun i ↦ ns (BVar.finToSigma Δ i))
      (Finset.mem_univ (BVar.sigmaToFin ⟨s, u⟩))
  let _ : L.MSStructure (G (n₀ + 1)) := instG (n₀ + 1)
  let _ : L.MSStructure (G n₀) := instG n₀
  let v₀ : ∀ s, BVar Δ s → G n₀ s := fun s u ↦
    @natChainEmbedding S L G instG step (ns ⟨s, u⟩) n₀ (hle_n₀ s u) s (xs_st ⟨s, u⟩)
  have hv₀_eq : ∀ s (u : BVar Δ s),
      @MSDirectLimit.of S L ℕ _ _ G instG _ hf inferInstance n₀ s (v₀ s u) = v s u := fun s u ↦ by
    rw [MSDirectLimit.of_apply,
      @MSDirectLimit.ofStage_map S L ℕ _ _ G instG _ hf (ns ⟨s, u⟩) n₀ (hle_n₀ s u),
      ← MSDirectLimit.of_apply]
    exact hxs_st ⟨s, u⟩
  let σ : L[[G n₀]].MSSentence :=
    MSSentence.constantsVarsEquiv.symm (ψ.relabelFree fun ⦃s⦄ u ↦ v₀ s u)
  have hσ_E : σ.IsExistential := by
    dsimp only [σ]; rw [MSSentence.constantsVarsEquiv_symm_apply]
    exact ((hψ.mapVars _).mapVars _).varsToConstants
  let of_next : G (n₀ + 1) ↪[L] N := @MSDirectLimit.of S L ℕ _ _ G instG _ hf inferInstance (n₀ + 1)
  let h_into_K : G (n₀ + 1) ↪[L] K := f.comp of_next
  have hcomp_step : ∀ s (x : G n₀ s),
      (h_into_K.comp (step n₀)) s x =
        f s (@MSDirectLimit.of S L ℕ _ _ G instG _ hf inferInstance n₀ s x) := fun s x ↦ by
    dsimp only [h_into_K, of_next, Embedding.comp_apply]
    congr 1
    exact @MSDirectLimit.ofStage_natChainEmbedding_step S L G instG step n₀ s x
  have hσ_K : @MSSentence.Realize S L[[G n₀]] K
      (@MSStructure.withConstants S L K _ (G n₀) (h_into_K.comp (step n₀))) σ := by
    rw [← MSSentence.realize_constantsVarsEquiv (L := L) (h_into_K.comp (step n₀)) σ,
      _root_.Equiv.apply_symm_apply, MSFormula.realize_iff, MSBoundedFormula.realize_relabelFree]
    refine Eq.mp (congrArg₂ (MSBoundedFormula.Realize ψ) ?_ rfl) hK_ψ
    funext s u; rw [← hv₀_eq s u, ← hcomp_step s (v₀ s u)]
  have hσ_next : @MSSentence.Realize S L[[G n₀]] (G (n₀ + 1))
      (@MSStructure.withConstants S L (G (n₀ + 1)) (instG (n₀ + 1)) (G n₀) (step n₀)) σ :=
    nextRefl (seq n₀) σ hσ_E ⟨K, inferInstance, hKT, h_into_K, hσ_K⟩
  rw [← @MSSentence.realize_constantsVarsEquiv S L (G n₀) (G (n₀ + 1)) (instG (n₀ + 1))
      (step n₀) σ, _root_.Equiv.apply_symm_apply, MSFormula.realize_iff,
      MSBoundedFormula.realize_relabelFree] at hσ_next
  have hN_ψ := of_next.realize_of_isExistential hψ
    (fun s u ↦ step n₀ s (v₀ s u)) BVar.elimNil hσ_next
  rw [BVar.eq_elimNil (fun ⦃s⦄ u ↦ of_next s (BVar.elimNil u))] at hN_ψ
  refine Eq.mp (congrArg₂ (MSBoundedFormula.Realize ψ) ?_ rfl) hN_ψ
  funext s u
  exact (@MSDirectLimit.ofStage_natChainEmbedding_step S L G instG step n₀ s (v₀ s u)).trans
    (hv₀_eq s u)

private lemma models_of_isModelCompanion_of_isInductive {T Tstar : L.MSTheory}
    (hInd : T.IsInductive) (hMC : T.IsModelCompanion Tstar)
    (M : S → Type w₁) [L.MSStructure M] (hM : M ⊨ Tstar) :
    M ⊨ T := by
  obtain ⟨M₀, inst₀, ⟨g⟩⟩ := exists_small_elementaryEmbedding (L := L) M
  let _ := inst₀
  have hM₀ : M₀ ⊨ Tstar := fun φ hφ ↦ (g.map_sentence φ).mpr (hM φ hφ)
  have hT₀ : M₀ ⊨ T :=
    models_of_mutual_embed_of_isModelComplete hMC.isModelComplete
      (fun N instN hN ↦ by let _ := instN; exact hMC.exists_embedding_of_models_right N hN)
      (fun K instK hK ↦ by let _ := instK; exact hMC.exists_embedding_of_models_left K hK)
      (fun B instB fB hB_mod ↦ by
        let _ := instB
        exact hInd.models_msDirectLimit B (natChainEmbedding fB)
          (isMSDirectedSystem_natChainEmbedding fB) hB_mod)
      M₀ hM₀
  exact fun φ hφ ↦ (g.map_sentence φ).mp (hT₀ φ hφ)

private lemma realize_of_isUniversalExistential_of_reflect_existential
    {M : S → Type w₁} {N : S → Type w₂} [L.MSStructure M] [L.MSStructure N] (f : M ↪[L] N)
    (hrefl : ∀ {Δ : List S} (ψ : L.MSFormula (BVar Δ)), ψ.IsExistential →
      ∀ v : (∀ s, BVar Δ s → M s), ψ.Realize (fun s u ↦ f s (v s u)) → ψ.Realize v)
    {α : S → Type z₁} (v : ∀ s, α s → M s) {Γ : List S} {φ : L.MSBoundedFormula α Γ}
    (hφ : φ.IsUniversalExistential) (xs : ∀ ⦃s⦄, BVar Γ s → M s) :
    φ.Realize (fun s a ↦ f s (v s a)) (fun ⦃s⦄ u ↦ f s (xs u)) → φ.Realize v xs := by
  induction hφ with
  | @of_isExistential Γ' χ hE =>
    intro hN
    let ψ_sh : L.MSFormula (fun s ↦ α s ⊕ BVar Γ' s) := χ.mapVars fun ⦃_⦄ x ↦ Sum.inl x
    obtain ⟨Δ, g, ψ₀, hψ₀_E, hψ_eq⟩ := (hE.mapVars (fun ⦃_⦄ x ↦ Sum.inl x)).exists_bvar_relabelFree
    let wM : ∀ s, BVar Δ s → M s := fun s u ↦ Sum.elim (v s) (@xs s) (@g s u)
    have hψ_N : MSFormula.Realize (M := N) ψ₀ (fun s u ↦ f s (wM s u)) := by
      have h1 : MSBoundedFormula.Realize ψ_sh
          (fun s ↦ Sum.elim (fun a ↦ f s (v s a)) (fun u ↦ f s (xs u))) BVar.elimNil := by
        dsimp [ψ_sh]; rw [MSBoundedFormula.realize_mapVars]; exact hN
      dsimp only [ψ_sh] at h1
      rw [hψ_eq, MSBoundedFormula.realize_relabelFree] at h1
      refine Eq.mp (congrArg₂ (MSBoundedFormula.Realize ψ₀) ?_ rfl) h1
      funext s u; dsimp only [wM]; cases @g s u <;> rfl
    have hψ_M := hrefl ψ₀ hψ₀_E wM hψ_N
    have h2 : MSBoundedFormula.Realize ψ_sh (fun s ↦ Sum.elim (v s) (@xs s)) BVar.elimNil := by
      dsimp only [ψ_sh]; rw [hψ_eq, MSBoundedFormula.realize_relabelFree]; exact hψ_M
    dsimp [ψ_sh] at h2; rwa [MSBoundedFormula.realize_mapVars] at h2
  | bot => exact False.elim
  | top => intro _; simp
  | inf _ _ ih₁ ih₂ =>
    intro h; rw [MSBoundedFormula.realize_inf] at h ⊢; exact ⟨ih₁ xs h.1, ih₂ xs h.2⟩
  | sup _ _ ih₁ ih₂ =>
    intro h; rw [MSBoundedFormula.realize_sup] at h ⊢
    exact h.elim (fun h₁ ↦ Or.inl (ih₁ xs h₁)) (fun h₂ ↦ Or.inr (ih₂ xs h₂))
  | @all Γ' s₀ θ _ ih =>
    intro h a
    have hN_a := h (f s₀ a)
    rw [← BVar.comp_cons (fun s x ↦ f s x) a xs] at hN_a
    exact ih (BVar.cons a xs) hN_a

private lemma exists_embedding_models_of_isModelCompanion {T Tstar : L.MSTheory}
    (hMC : T.IsModelCompanion Tstar)
    (K : S → Type w₁) [L.MSStructure K] (hKT : K ⊨ T) :
    ∃ (N' : S → Type (max u v w w₁)) (instN' : L.MSStructure N'),
      @MSTheory.Models S L N' instN' Tstar ∧ Nonempty (@Embedding S L K N' _ instN') := by
  classical
  let Θ : L[[K]].MSTheory := (L.lhomWithConstants K).onTheory Tstar ∪ qfreeDiagram L K
  have hsat : Θ.IsSatisfiable := by
    rw [MSTheory.isSatisfiable_iff_isFinitelySatisfiable]
    intro F hF
    let F_qf : Finset L[[K]].MSSentence := F.filter (· ∈ qfreeDiagram L K)
    let δ_conj : L[[K]].MSSentence := MSBoundedFormula.listInf F_qf.toList
    have hδ_qf : δ_conj.IsQF := MSBoundedFormula.IsQF.listInf fun _ hs ↦
      (Finset.mem_filter.mp (Finset.mem_toList.mp hs)).2.1
    have hδ_K : @MSSentence.Realize S L[[K]] K (selfExpansion L K) δ_conj := by
      let _ := selfExpansion L K
      rw [MSSentence.realize_iff, MSBoundedFormula.realize_listInf]
      intro _ hs; exact (Finset.mem_filter.mp (Finset.mem_toList.mp hs)).2.2
    let φ_K : L.MSFormula K := MSSentence.constantsVarsEquiv δ_conj
    have hφ_qf : φ_K.IsQF := (MSSentence.isQF_constantsVarsEquiv_iff δ_conj).mpr hδ_qf
    have hφ_real : φ_K.Realize (M := K) (fun _ x ↦ x) :=
      (MSSentence.realize_constantsVarsEquiv (L := L) (fun _ x ↦ x) δ_conj).mpr hδ_K
    obtain ⟨Δ, g, ψ₀, hψ₀_eq⟩ := MSBoundedFormula.exists_bvar_relabelFree φ_K
    have hψ₀_qf : ψ₀.IsQF := by
      rw [hψ₀_eq, MSBoundedFormula.isQF_relabelFree_iff] at hφ_qf; exact hφ_qf
    have hψ₀_K : MSFormula.Realize (M := K) ψ₀ (fun r u ↦ @g r u) := by
      rwa [MSFormula.realize_iff, hψ₀_eq, MSBoundedFormula.realize_relabelFree] at hφ_real
    let X : ∀ s, Set (K s) := fun s ↦ Set.range (@g s)
    have : ∀ s, Small.{max u v w} (BVar Δ s) := fun s ↦
      small_of_injective (β := Fin Δ.length) (f := fun u ↦ BVar.sigmaToFin ⟨s, u⟩)
        fun u₁ u₂ h ↦ by
          rcases Sigma.mk.inj_iff.mp ((BVar.sigmaEquivFin Δ).injective h) with ⟨_, hu⟩
          exact eq_of_heq hu
    have : ∀ s, Small.{max u v w} ↥(X s) := fun s ↦ by dsimp [X]; infer_instance
    obtain ⟨EK, hXEK, hSmK⟩ :=
      exists_elementarySubstructure_le_small.{u, v, w, w₁, 0} (L := L) K X
    let eK : ∀ s, EK.Carrier s ≃ Shrink.{max u v w} (EK.Carrier s) :=
      fun s ↦ @equivShrink.{max u v w} (EK.Carrier s) (hSmK s)
    let K₀ : S → Type (max u v w) := fun s ↦ Shrink.{max u v w} (EK.Carrier s)
    let instK₀ : L.MSStructure K₀ := Equiv.inducedStructure (L := L) eK
    let _ := instK₀
    let gK : K₀ ↪ₑ[L] K := EK.subtype.comp (Equiv.ofEquiv eK).symm.toElementaryEmbedding
    have hK₀_T : K₀ ⊨ T := fun φ hφ ↦ (gK.map_sentence φ).mpr (hKT φ hφ)
    obtain ⟨N₀, instN₀, hN₀_star, ⟨e₀⟩⟩ := hMC.exists_embedding_of_models_left K₀ hK₀_T
    let _ := instN₀
    have hneN₀ : ∀ r, K r → Nonempty (N₀ r) := fun r x ↦ by
      let θ : L.MSSentence :=
        MSBoundedFormula.ex r (.equal (.var (Sum.inr .zero)) (.var (Sum.inr .zero)))
      obtain ⟨x₀, _⟩ := MSBoundedFormula.realize_ex.mp
        ((gK.map_sentence θ).mpr (MSBoundedFormula.realize_ex.mpr ⟨x, rfl⟩))
      exact ⟨e₀ r x₀⟩
    let valN₀ : ∀ r, K r → N₀ r := fun r x ↦
      if hx : x ∈ EK.carrier r then e₀ r (eK r ⟨x, hx⟩) else Classical.choice (hneN₀ r x)
    have hvalN₀_g : ∀ r (u : BVar Δ r), valN₀ r (@g r u) = e₀ r (eK r ⟨@g r u, hXEK r ⟨u, rfl⟩⟩) :=
      fun r u ↦ dite_eq_left_of_eq_true (eq_true (hXEK r ⟨u, rfl⟩))
    have hψ₀_K₀ : MSFormula.Realize (M := K₀) ψ₀ (fun r u ↦ eK r ⟨@g r u, hXEK r ⟨u, rfl⟩⟩) := by
      refine (gK.map_formula ψ₀ _).mp (Eq.mp (congrArg (MSFormula.Realize ψ₀) ?_) hψ₀_K)
      funext r u
      exact (congrArg Subtype.val ((eK r).symm_apply_apply ⟨@g r u, hXEK r ⟨u, rfl⟩⟩)).symm
    have hψ₀_N₀ := (e₀.realize_of_isQF hψ₀_qf
      (fun r u ↦ eK r ⟨@g r u, hXEK r ⟨u, rfl⟩⟩) BVar.elimNil).mpr hψ₀_K₀
    rw [BVar.eq_elimNil (fun ⦃s⦄ u ↦ e₀ s (BVar.elimNil u))] at hψ₀_N₀
    have hδ_N₀ : @MSSentence.Realize S L[[K]] N₀
        (MSStructure.withConstants (L := L) valN₀) δ_conj := by
      rw [← MSSentence.realize_constantsVarsEquiv (L := L) valN₀ δ_conj]
      have hφ_eq : MSSentence.constantsVarsEquiv δ_conj = ψ₀.relabelFree g := hψ₀_eq
      rw [hφ_eq, MSFormula.realize_iff, MSBoundedFormula.realize_relabelFree]
      refine Eq.mp (congrArg₂ ψ₀.Realize ?_ rfl) hψ₀_N₀
      funext r u; exact (hvalN₀_g r u).symm
    let instN₀_K : L[[K]].MSStructure N₀ := MSStructure.withConstants (L := L) valN₀
    have _ : (L.lhomWithConstants K).IsExpansionOn N₀ := LHom.isExpansionOn_withConstants valN₀
    let _ := instN₀_K
    refine MSTheory.isSatisfiable_of_models (L := L[[K]]) N₀ fun χ hχ ↦ ?_
    rcases hF hχ with ⟨ξ, hξ, rfl⟩ | hFqf
    · exact ((L.lhomWithConstants K).realize_onSentence ξ).mpr (hN₀_star ξ hξ)
    · have hχ_qf : χ ∈ F_qf := Finset.mem_filter.mpr ⟨hχ, hFqf⟩
      rw [MSSentence.realize_iff, MSBoundedFormula.realize_listInf] at hδ_N₀
      exact hδ_N₀ χ (Finset.mem_toList.mpr hχ_qf)
  obtain ⟨N', instN'_K, hN'⟩ := hsat
  let instN' : L.MSStructure N' := (L.lhomWithConstants K).reduct N'
  have _ : @LHom.IsExpansionOn S L L[[K]] (L.lhomWithConstants K) N' instN' instN'_K :=
    @LHom.isExpansionOn_reduct S L L[[K]] (L.lhomWithConstants K) N' instN'_K
  let gFun : ∀ s, K s → N' s := fun s x ↦ @constantMap S L[[K]] N' instN'_K s (con x)
  have hwith : @MSStructure.withConstants S L N' instN' K gFun = instN'_K :=
    MSStructure.withConstants_constantMap instN'_K
  let gEmb : @Embedding S L K N' _ instN' :=
    @embeddingOfModelsQfreeDiagram S L K N' _ instN' gFun fun ξ hξ ↦ by
      rw [hwith]; exact hN' ξ (Or.inr hξ)
  have hN'_star : @MSTheory.Models S L N' instN' Tstar := fun ξ hξ ↦ by
    let _ := instN'; let _ := instN'_K
    exact ((L.lhomWithConstants K).realize_onSentence ξ).mp (hN' _ (Or.inl ⟨ξ, hξ, rfl⟩))
  exact ⟨N', instN', hN'_star, ⟨gEmb⟩⟩

/-- **Existentially Closed Characterization of the Model Companion**: when `T` is inductive
and `Tstar` is a model companion of `T`, across every carrier universe `w₁`, the
models `M : S → Type w₁` of `Tstar` are precisely the existentially closed models of `T`. -/
theorem MSTheory.IsModelCompanion.models_iff_isExistentiallyClosed {T Tstar : L.MSTheory}
    (hInd : T.IsInductive) (hMC : T.IsModelCompanion Tstar)
    (M : S → Type w₁) [L.MSStructure M] :
    M ⊨ Tstar ↔ T.IsExistentiallyClosed M := by
  refine ⟨fun hM_star ↦ MSTheory.isExistentiallyClosed_iff.mpr
      ⟨models_of_isModelCompanion_of_isInductive hInd hMC M hM_star,
        fun K _ hKT f Δ ψ hψ v hK_ψ ↦ ?_⟩,
    fun hEC ↦ ?_⟩
  · obtain ⟨N', instN', hN'_star, ⟨g⟩⟩ := exists_embedding_models_of_isModelCompanion hMC K hKT
    let _ := instN'
    have hN'_ψ := g.realize_of_isExistential hψ (fun s u ↦ f s (v s u)) BVar.elimNil hK_ψ
    rw [BVar.eq_elimNil (fun ⦃s⦄ u ↦ g s (BVar.elimNil u))] at hN'_ψ
    exact ((hMC.isModelComplete.toElementaryEmbedding hM_star hN'_star
      (g.comp f)).map_formula ψ v).mp hN'_ψ
  · obtain ⟨N₁, instN₁, hN₁_star, ⟨e₀⟩⟩ :=
      exists_embedding_models_of_isModelCompanion hMC M hEC.models
    let _ := instN₁
    have hN₁_T : N₁ ⊨ T := models_of_isModelCompanion_of_isInductive hInd hMC N₁ hN₁_star
    obtain ⟨T₀, hT₀_UE, hT₀_iff⟩ := hMC.isModelComplete.isInductive
    have hM_T₀ : M ⊨ T₀ := fun φ hφ ↦ by
      have hN₁_φ : N₁ ⊨ φ :=
        (MSTheory.SemanticallyEquivalent.models_iff hT₀_iff N₁).mp hN₁_star φ hφ
      have hrefl_φ := realize_of_isUniversalExistential_of_reflect_existential e₀
        (fun ψ hψ v hN₁_ψ ↦ hEC.realize_formula_of_isExistential N₁ hN₁_T e₀ ψ hψ v hN₁_ψ)
        (fun _ a ↦ a.elim) (hT₀_UE φ hφ) BVar.elimNil
      have hv : (fun s (a : Empty) ↦ e₀ s a.elim) = fun _ ↦ Empty.elim :=
        funext fun _ ↦ funext fun a ↦ a.elim
      rw [hv, BVar.eq_elimNil (fun ⦃s⦄ u ↦ e₀ s (BVar.elimNil u))] at hrefl_φ
      exact hrefl_φ hN₁_φ
    exact (MSTheory.SemanticallyEquivalent.models_iff hT₀_iff M).mpr hM_T₀

/-- **Elementarity Criterion for Existence of a Model Companion**: an inductive multi-sorted
theory `T` has a model companion if and only if the class of existentially closed models of `T` in
`Type (max u v w)` is elementary (axiomatized by some `Tstar : L.MSTheory`). -/
theorem MSTheory.IsInductive.exists_isModelCompanion_iff {T : L.MSTheory}
    (hInd : T.IsInductive) :
    (∃ Tstar : L.MSTheory, T.IsModelCompanion Tstar) ↔
      ∃ Tstar : L.MSTheory, ∀ (M : S → Type (max u v w)) [L.MSStructure M],
        M ⊨ Tstar ↔ T.IsExistentiallyClosed M := by
  refine ⟨fun ⟨Tstar, hMC⟩ ↦ ⟨Tstar, fun M _ ↦ hMC.models_iff_isExistentiallyClosed hInd M⟩,
    fun ⟨Tstar, hax⟩ ↦ ⟨Tstar, MSTheory.isModelCompanion_iff.mpr ⟨?_, ?_, ?_⟩⟩⟩
  · refine ((MSTheory.isModelComplete_tfae Tstar).out 1 2).mpr ?_
    intro M N _ _ hM hN f Δ ψ hψ v hN_ψ
    have hEC_M : T.IsExistentiallyClosed M := (hax M).mp hM
    have hEC_N : T.IsExistentiallyClosed N := (hax N).mp hN
    exact hEC_M.realize_formula_of_isExistential N hEC_N.models f ψ hψ v hN_ψ
  · intro M _ hMT
    obtain ⟨N, instN, hEC_N, hf⟩ := hInd.exists_embedding_isExistentiallyClosed M hMT
    exact ⟨N, instN, (@hax N instN).mpr hEC_N, hf⟩
  · intro N instN hN_star
    exact ⟨N, instN, ((hax N).mp hN_star).models, ⟨Embedding.refl L N⟩⟩

/-- Positive witness for `MSTheory.IsExistentiallyClosed` on nontrivial sort and structure
carriers. -/
theorem MSTheory.exists_isExistentiallyClosed :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (T : L.MSTheory) (M : S → Type (max u v w)) (_ : ∀ s, Nontrivial (M s))
      (inst : L.MSStructure M),
      @MSTheory.IsExistentiallyClosed S L T M inst := by
  obtain ⟨S₀, hS₀, L₀, T₀, M₀, hntM₀, inst₀, hmod₀, hQE⟩ :=
    MSTheory.exists_satisfiable_hasQuantifierElimination.{u, v, w}
  let _ := inst₀
  exact ⟨S₀, hS₀, L₀, T₀, M₀, hntM₀, inst₀, hQE.isModelComplete.isExistentiallyClosed hmod₀⟩

private abbrev oneConstLangComp (S : Type w) : MSLanguage.{u, v, w} S :=
  (MSLanguage.empty.{u, v, w} S)[[fun _ : S ↦ Unit]]

private def oneConstTermComp {S : Type w} {α : S → Type w} (s : S) :
    (oneConstLangComp.{u, v, w} S).MSTerm α s :=
  .func (n := 0) (σ := Fin.elim0) (con (s := s) ()) (fun i ↦ i.elim0)

@[instance_reducible] private def instOneConstBoolComp (S : Type w) :
    (oneConstLangComp.{u, v, w} S).MSStructure (fun _ ↦ ULift.{max u v w} Bool) :=
  @MSStructure.withConstants S (MSLanguage.empty.{u, v, w} S) (fun _ ↦ ULift.{max u v w} Bool)
    ⟨fun f _ ↦ f.elim, fun r ↦ r.elim⟩ _ (fun _ _ ↦ ULift.up false)

private def oneConstAtMostTwo {S : Type w} (s : S) :
    (oneConstLangComp.{u, v, w} S).MSSentence :=
  MSBoundedFormula.all s <| MSBoundedFormula.all s <|
    ((.equal (.var (Sum.inr (.succ .zero))) (oneConstTermComp s)) ⊔
      (.equal (.var (Sum.inr .zero)) (oneConstTermComp s))) ⊔
      (.equal (.var (Sum.inr (.succ .zero))) (.var (Sum.inr .zero)))

private def oneConstExOther {S : Type w} (s : S) :
    (oneConstLangComp.{u, v, w} S).MSSentence :=
  MSBoundedFormula.ex s (∼(.equal (.var (Sum.inr .zero)) (oneConstTermComp s)))

attribute [local instance] instOneConstBoolComp in
private lemma nonempty_embedding_oneConstBool {S₀ : Type w}
    (K : S₀ → Type (max u v w)) [(oneConstLangComp.{u, v, w} S₀).MSStructure K]
    (hK : K ⊨ ({ φ | ∃ s : S₀, φ = oneConstAtMostTwo.{u, v, w} s } :
      (oneConstLangComp.{u, v, w} S₀).MSTheory)) :
    Nonempty (K ↪[oneConstLangComp.{u, v, w} S₀] fun _ ↦ ULift.{max u v w} Bool) := by
  classical
  let L₀ := oneConstLangComp.{u, v, w} S₀
  let cK (s : S₀) : K s := MSStructure.funMap (L := L₀) (con (s := s) ()) (fun i ↦ i.elim0)
  have hK_two : ∀ (s : S₀) (x y : K s), x = cK s ∨ y = cK s ∨ x = y := fun s x y ↦ by
    have h := hK (oneConstAtMostTwo s) ⟨s, rfl⟩ x y
    rw [MSBoundedFormula.realize_sup, MSBoundedFormula.realize_sup] at h
    have hc : (MSBoundedFormula.equal (L := L₀) (.var (Sum.inr .zero))
        (oneConstTermComp s)).Realize (fun _ ↦ Empty.elim)
        (BVar.cons y (BVar.cons x BVar.elimNil)) ↔ y = cK s :=
      Eq.to_iff (congrArg (y = ·)
        (congrArg (MSStructure.funMap (L := L₀) (con (s := s) ())) (funext fun i ↦ i.elim0)))
    rcases h with (hx | hy) | hxy
    · exact Or.inl (hx.trans
        (congrArg (MSStructure.funMap (L := L₀) (con (s := s) ())) (funext fun i ↦ i.elim0)))
    · exact Or.inr (Or.inl (hc.mp hy))
    · exact Or.inr (Or.inr hxy)
  refine ⟨{
    toEmbedding := fun s ↦ ⟨fun x ↦ ULift.up (!decide (x = cK s)), fun x y hxy ↦ by
      have hdec : decide (x = cK s) = decide (y = cK s) := Bool.not_inj (ULift.up.inj hxy)
      rcases hK_two s x y with rfl | rfl | h_eq
      · exact (of_decide_eq_true (hdec.symm.trans (decide_eq_true rfl))).symm
      · exact of_decide_eq_true (hdec.trans (decide_eq_true rfl))
      · exact h_eq⟩
    map_fun' := fun {n σ_f s} sym xs ↦ by
      rcases sym with f | u; · exact f.elim
      rcases n with _ | _
      · cases (funext fun i : Fin 0 ↦ i.elim0 : σ_f = Fin.elim0)
        cases (funext fun i : Fin 0 ↦ i.elim0 : xs = fun i ↦ i.elim0)
        have hu : (Sum.inr u : L₀.Functions 0 Fin.elim0 s) = con (s := s) () := by cases u; rfl
        rw [hu]; exact congrArg ULift.up (by simp [cK])
      · exact u.elim
    map_rel' := fun r _ ↦ r.elim PEmpty.elim PEmpty.elim }⟩

attribute [local instance] instOneConstBoolComp in
/-- Positive witness for `MSTheory.IsModelCompanion` with genuinely non-equivalent theories
`T ≠ Tstar` (`¬ T.SemanticallyEquivalent Tstar` and `¬ T.IsModelComplete`): over the language with
one constant `c_s` per sort, `T` asserts `∀ x y : s, x = c_s ∨ y = c_s ∨ x = y` (`≤ 2` elements per
sort, allowing 1-element models), while `Tstar` additionally asserts `∃ x : s, x ≠ c_s` (exact size
`2` in every sort). -/
theorem MSTheory.exists_isModelCompanion :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (T Tstar : L.MSTheory) (_ : T ≠ Tstar) (_ : ¬ T.SemanticallyEquivalent Tstar)
      (M : S → Type (max u v w)) (_ : ∀ s, Nontrivial (M s))
      (inst : L.MSStructure M) (_ : @MSTheory.Models S L M inst T),
      T.IsModelCompanion Tstar := by
  let S₀ := ULift.{w} ℕ
  let s₀ : S₀ := ULift.up 0
  let L₀ := oneConstLangComp.{u, v, w} S₀
  let T : L₀.MSTheory := { φ | ∃ s : S₀, φ = oneConstAtMostTwo s }
  let Tstar : L₀.MSTheory := { φ | ∃ s : S₀, φ = oneConstAtMostTwo s ∨ φ = oneConstExOther s }
  let M₀ : S₀ → Type (max u v w) := fun _ ↦ ULift.{max u v w} Bool
  have hntM₀ : ∀ s : S₀, Nontrivial (M₀ s) := fun _ ↦
    ⟨⟨ULift.up false, ULift.up true, fun h ↦ Bool.false_ne_true (ULift.up.inj h)⟩⟩
  have hmod_star : M₀ ⊨ Tstar := by
    rintro _ ⟨s, rfl | rfl⟩
    · rintro ⟨false | true⟩ ⟨false | true⟩
      · exact MSBoundedFormula.realize_sup.mpr (.inl (MSBoundedFormula.realize_sup.mpr (.inl rfl)))
      · exact MSBoundedFormula.realize_sup.mpr (.inl (MSBoundedFormula.realize_sup.mpr (.inl rfl)))
      · exact MSBoundedFormula.realize_sup.mpr (.inl (MSBoundedFormula.realize_sup.mpr (.inr rfl)))
      · exact MSBoundedFormula.realize_sup.mpr (Or.inr rfl)
    · exact MSBoundedFormula.realize_ex.mpr
        ⟨ULift.up true, fun h ↦ Bool.false_ne_true (ULift.up.inj h.symm)⟩
  have hmod_T : M₀ ⊨ T := fun φ ⟨s, hs⟩ ↦ hmod_star φ ⟨s, Or.inl hs⟩
  let M_unit : S₀ → Type (max u v w) := fun _ ↦ PUnit.{max u v w + 1}
  let inst_unit : L₀.MSStructure M_unit :=
    @MSStructure.withConstants S₀ (MSLanguage.empty.{u, v, w} S₀) M_unit
      ⟨fun f _ ↦ f.elim, fun r ↦ r.elim⟩ _ (fun _ _ ↦ PUnit.unit)
  have hnot_equiv : ¬ T.SemanticallyEquivalent Tstar := by
    intro heq
    let _ := inst_unit
    have hunit_T : M_unit ⊨ T := by
      rintro _ ⟨_, rfl⟩ ⟨⟩ ⟨⟩; exact MSBoundedFormula.realize_sup.mpr (Or.inr rfl)
    obtain ⟨⟨⟩, hne⟩ := MSBoundedFormula.realize_ex.mp
      ((heq M_unit).mp hunit_T (oneConstExOther s₀) ⟨s₀, Or.inr rfl⟩)
    exact hne rfl
  have hT_ne : T ≠ Tstar := fun h ↦ hnot_equiv (h ▸ fun _ _ ↦ Iff.rfl)
  have hiso_M₀ : ∀ (K : S₀ → Type (max u v w)) [L₀.MSStructure K], K ⊨ Tstar →
      Nonempty (K ≃[L₀] M₀) := by
    intro K _ hK
    have hKT : K ⊨ T := fun φ ⟨s, hs⟩ ↦ hK φ ⟨s, Or.inl hs⟩
    obtain ⟨f⟩ := nonempty_embedding_oneConstBool K hKT
    have hsurj : ∀ s, Function.Surjective (f s) := by
      intro s b
      let cK : K s := MSStructure.funMap (L := L₀) (con (s := s) ()) (fun i ↦ i.elim0)
      have hfc : f s cK = ULift.up false := f.map_fun (con (s := s) ()) (fun i ↦ i.elim0)
      obtain ⟨d, hd⟩ := MSBoundedFormula.realize_ex.mp (hK (oneConstExOther s) ⟨s, Or.inr rfl⟩)
      have hd_ne : d ≠ cK := fun heq ↦ hd (heq.trans
        (congrArg (MSStructure.funMap (L := L₀) (con (s := s) ())) (funext fun i ↦ i.elim0)).symm)
      have hfd_ne : f s d ≠ ULift.up false := fun h ↦ hd_ne (f.injective s (h.trans hfc.symm))
      rcases b with ⟨false | true⟩; · exact ⟨cK, hfc⟩
      refine ⟨d, ?_⟩; rcases hfd : f s d with ⟨false | true⟩; exacts [False.elim (hfd_ne hfd), rfl]
    exact ⟨⟨fun s ↦ _root_.Equiv.ofBijective (f s) ⟨f.injective s, hsurj s⟩,
      f.map_fun', f.map_rel'⟩⟩
  have hMC_star : Tstar.IsModelComplete := by
    intro M N _ _ hM hN f Δ φ v
    obtain ⟨eM⟩ := hiso_M₀ M hM
    obtain ⟨eN⟩ := hiso_M₀ N hN
    -- Any `L₀`-automorphism of `M₀` fixes `false` (`con ()`), hence fixes `true`, so is `refl`!
    let g := (eN.toEmbedding.comp f).comp eM.symm.toEmbedding
    have hg_false : ∀ s, g s (ULift.up false) = ULift.up false := fun s ↦
      g.map_fun (con (s := s) ()) (fun i ↦ i.elim0)
    have hg_id : ∀ s (b : M₀ s), g s b = b := fun s ⟨b⟩ ↦ by
      cases b; · exact hg_false s
      rcases hgt : g s (ULift.up true) with ⟨false | true⟩
      exacts [False.elim (Bool.false_ne_true
        (ULift.up.inj (g.injective s (hgt.trans (hg_false s).symm)).symm)), rfl]
    have hf_eq : ∀ s (x : M s), f s x = eN.symm s (eM s x) := fun s x ↦ by
      have h : eN s (f s (eM.symm s (eM s x))) = eM s x := hg_id s (eM s x)
      rw [eM.symm_apply_apply s x] at h
      exact (eN.symm_apply_apply s (f s x)).symm.trans (congrArg (eN.symm s) h)
    have hfv : (fun s u ↦ f s (v s u)) = fun s u ↦ (eN.symm.comp eM) s (v s u) :=
      funext fun s ↦ funext fun u ↦ hf_eq s (v s u)
    rw [hfv]
    have he := (eN.symm.comp eM).realize_boundedFormula φ v BVar.elimNil
    rwa [BVar.eq_elimNil (fun ⦃s⦄ u ↦ (eN.symm.comp eM) s (BVar.elimNil u))] at he
  exact ⟨S₀, nontrivial_ulift_nat, L₀, T, Tstar, hT_ne, hnot_equiv, M₀, hntM₀,
    instOneConstBoolComp S₀, hmod_T, MSTheory.isModelCompanion_iff.mpr ⟨hMC_star,
      fun K _ hK ↦ ⟨M₀, instOneConstBoolComp S₀, hmod_star, nonempty_embedding_oneConstBool K hK⟩,
      fun N instN hN ↦ ⟨N, instN, fun φ ⟨s, hs⟩ ↦ hN φ ⟨s, Or.inl hs⟩, ⟨Embedding.refl L₀ N⟩⟩⟩⟩

/-- Negative witness for `MSTheory.IsExistentiallyClosed` on nontrivial sort and structure
carriers: `(ULift Bool, ∅)` is a model of `∅` that is not existentially closed in `Mod(∅)`. -/
theorem MSTheory.exists_models_not_isExistentiallyClosed :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S) (T : L.MSTheory)
      (M : S → Type (max u v w)) (_ : ∀ s, Nontrivial (M s)) (inst : L.MSStructure M)
      (_ : @MSTheory.Models S L M inst T),
      ¬ @MSTheory.IsExistentiallyClosed S L T M inst := by
  obtain ⟨S₀, hS₀, L₀, M₁, M₂, hnt₁, _, inst₁, inst₂, emb, φ, hφ_E, h₂, hn₁⟩ :=
    exists_embedding_not_reflect_isExistential.{u, v, w}
  let _ := inst₁; let _ := inst₂
  exact ⟨S₀, hS₀, L₀, ∅, M₁, hnt₁, inst₁, fun _ h ↦ False.elim h,
    fun hEC ↦ hn₁ (hEC.realize_formula_of_isExistential M₂ (fun _ h ↦ False.elim h)
      emb φ hφ_E (fun _ u ↦ nomatch u) h₂)⟩

/-- Negative witness for `MSTheory.IsModelCompanion` on a nontrivial sort type. -/
theorem MSTheory.exists_not_isModelCompanion :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (T Tstar : L.MSTheory), ¬ T.IsModelCompanion Tstar := by
  obtain ⟨S₀, hS₀, L₀, T₀, hnMC⟩ := MSTheory.exists_not_isModelComplete.{u, v, w}
  exact ⟨S₀, hS₀, L₀, T₀, T₀, fun h ↦ hnMC h.isModelComplete⟩

end FirstOrder.MSLanguage

end ModelCompanion
