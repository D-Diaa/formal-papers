module

public import PaperLib.Algebra.ClusterScattering.SpeciesBongartz

/-!
# Support Tilting Mutation and Exchange Sequences

This module constructs minimal left approximations, the exchange dichotomy, and support tilting
mutation for acyclic species representations over finite extensions of `ZMod 2`.

## Main declarations

- `TauCeti.SpeciesRep.IsLeftApprox`, `TauCeti.SpeciesRep.MinLeftApprox`,
  `TauCeti.SpeciesRep.exists_minLeftApprox`,
  `TauCeti.SpeciesRep.minLeftApprox_coker_no_summand_inAdd`: minimal left `add(U)`-approximations
  and the cokernel summand obstruction.
- `TauCeti.SpeciesRep.SupportTilt.exists_univExt_inAdd_of_nonIso_bongartz`: minimal left universal
  extension of a non-Bongartz indecomposable complement.
- `TauCeti.SpeciesRep.SupportTilt.CaseAWitness`, `TauCeti.SpeciesRep.SupportTilt.CaseBWitness`,
  `TauCeti.SpeciesRep.SupportTilt.exists_caseA_of_not_epi`,
  `TauCeti.SpeciesRep.SupportTilt.exists_caseB_of_epi`,
  `TauCeti.SpeciesRep.SupportTilt.exchangeCase`: Case A (representation complement) vs Case B
  (shifted projective complement) exchange dichotomy.
- `TauCeti.SpeciesRep.SupportTilt.bongartzComp_end_dim`,
  `TauCeti.SpeciesRep.SupportTilt.exists_exchange_seq_inl`,
  `TauCeti.SpeciesRep.SupportTilt.exists_exchange_seq_inr`,
  `TauCeti.SpeciesRep.SupportTilt.mutate`, `TauCeti.SpeciesRep.SupportTilt.mutate_isGreen_self`,
  `TauCeti.SpeciesRep.SupportTilt.mutate_gVec_self`: support tilting mutation, green/red flip, and
  unified `g`-vector exchange formula.
-/

@[expose] public section

noncomputable section

open Matrix

namespace TauCeti

namespace SpeciesRep

variable {n : ℕ} {B₀ : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ}
variable {hB₀ : B₀.IsSkewSymmetrizer d}

/-! ### 0. Elementary Homological Helpers -/

section Helpers

/-- The identity endomorphism of a representation with nonzero total dimension is nonzero. -/
theorem id_ne_zero_of_totalDim_ne_zero {X : SpeciesRep hB₀} (hX : X.totalDim ≠ 0) :
    RepHom.id X ≠ 0 := by
  intro h0; apply hX; rw [totalDim_eq_zero_iff]; intro i
  refine ⟨fun x y ↦ ?_⟩
  have hx : x = 0 := congr_arg (fun f : RepHom X X ↦ f.apply i x) h0
  have hy : y = 0 := congr_arg (fun f : RepHom X X ↦ f.apply i y) h0
  exact hx.trans hy.symm

/-- A representation with nonzero total dimension has positive `ZMod 2`-endomorphism dimension. -/
theorem finrank_end_pos_of_totalDim_ne_zero {X : SpeciesRep hB₀} (hX : X.totalDim ≠ 0) :
    0 < Module.finrank (ZMod 2) (RepHom X X) :=
  Module.finrank_pos_iff.mpr ⟨⟨RepHom.id X, 0, id_ne_zero_of_totalDim_ne_zero hX⟩⟩

/-- A representation admitting a split monomorphism into `B` lies in `add(B)`. -/
theorem inAdd_of_splitMono {A B : SpeciesRep hB₀} {f : RepHom A B} {r : RepHom B A}
    (hrf : r.comp f = RepHom.id A) : InAdd B A := by
  have hr_epi : r.IsEpi := RepHom.isEpi_of_comp (hrf ▸ (RepHom.isIso_id A).2)
  have hse : ShortExact (Subrep.ker r).incl r := ShortExact.ofKer r hr_epi
  exact inAdd_directSummand (hse.isoProdOfSplitsRight f hrf) (inAdd_self B)

/-- `Hom(X^{\oplus s}, Y)` has `ZMod 2`-dimension `s * finrank Hom(X, Y)`. -/
theorem finrank_hom_powRep_left (X Y : SpeciesRep hB₀) (s : ℕ) :
    Module.finrank (ZMod 2) (RepHom (powRep X s) Y) =
      s * Module.finrank (ZMod 2) (RepHom X Y) := by
  rw [(homPiLeft (fun _ : Fin s ↦ X) Y).finrank_eq, Module.finrank_pi_fintype]
  simp [Finset.sum_const, smul_eq_mul]

/-- `Ext1(Y^{\oplus m}, X)` has `ZMod 2`-dimension `m * finrank Ext1(Y, X)`. -/
theorem finrank_ext1_powRep_left (Y X : SpeciesRep hB₀) (m : ℕ) :
    Module.finrank (ZMod 2) (RepExt1 (powRep Y m) X) =
      m * Module.finrank (ZMod 2) (RepExt1 Y X) := by
  rw [(ext1PiLeft (fun _ : Fin m ↦ Y) X).finrank_eq, Module.finrank_pi_fintype]
  simp [Finset.sum_const, smul_eq_mul]

/-- The canonical inclusion into a finite product representation is a monomorphism. -/
theorem piIncl_isMono {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : ι → SpeciesRep hB₀) (t : ι) : (piIncl F t).IsMono := by
  intro i x y h; have ht := congr_fun h t
  change Pi.single (M := fun q ↦ (F q).space i) t x t =
    Pi.single (M := fun q ↦ (F q).space i) t y t at ht
  simpa using ht

/-- The left inclusion `V → V ⊕ W` into a binary product representation is a monomorphism. -/
theorem prodInl_isMono (V W : SpeciesRep hB₀) : (prodInl V W).IsMono :=
  (ShortExact.ofProd V W).mono

/-- If `g ∘ f` is a monomorphism, then `f` is a monomorphism. -/
theorem isMono_of_comp {A B C : SpeciesRep hB₀} {f : RepHom A B} {g : RepHom B C}
    (h : (g.comp f).IsMono) : f.IsMono := fun i x y hxy ↦
  h i (by rw [RepHom.comp_apply, RepHom.comp_apply, hxy])

/-- In a short exact sequence `0 → X_B → U' → X_R → 0` with `U' ∈ add(U)` and indecomposable
`X_B ∉ add(U)`, the quotient map `q` is nonzero on every nonzero direct summand `S` of `U'`. -/
theorem shortExact_quot_ne_zero_on_summand {U X_B U' X_R S K : SpeciesRep hB₀}
    {f : RepHom X_B U'} {q : RepHom U' X_R}
    (hse : ShortExact f q) (hU' : InAdd U U') (hXB : IsIndec X_B)
    (hXB_not : ¬ InAdd U X_B) (e : RepIso (prodRep S K) U') (hS : S.totalDim ≠ 0) :
    q.comp (e.toHom.comp (prodInl S K)) ≠ 0 := by
  intro h0
  let ιS : RepHom S U' := e.toHom.comp (prodInl S K)
  let πS : RepHom U' S := (prodFst S K).comp e.invHom
  have hπι : πS.comp ιS = RepHom.id S := by
    calc
      πS.comp ιS = (prodFst S K).comp ((e.invHom.comp e.toHom).comp (prodInl S K)) := by
        simp only [πS, ιS, RepHom.comp_assoc]
      _ = (prodFst S K).comp (prodInl S K) := by rw [e.inv_comp, RepHom.id_comp]
      _ = RepHom.id S := by ext i x; rfl
  have hmem : ιS ∈ LinearMap.range (RepHom.postComp (U := S) f) := by
    rw [hse.range_postComp_hom_eq_ker S]; exact h0
  rcases hmem with ⟨h, hh⟩
  let r : RepHom X_B S := πS.comp f
  have hrh : r.comp h = RepHom.id S :=
    (RepHom.comp_assoc πS f h).trans ((congr_arg πS.comp hh).trans hπι)
  have hr_epi : r.IsEpi := RepHom.isEpi_of_comp (hrh ▸ (RepHom.isIso_id S).2)
  have hse_r : ShortExact (Subrep.ker r).incl r := ShortExact.ofKer r hr_epi
  have eXB : RepIso (prodRep (Subrep.ker r).toRep S) X_B := hse_r.isoProdOfSplitsRight h hrh
  have hKer0 : (Subrep.ker r).toRep.totalDim = 0 := (hXB.2 _ _ ⟨eXB.symm⟩).resolve_right hS
  have eSXB : RepIso S X_B := (RepIso.prodZeroLeft (Subrep.ker r).toRep S hKer0).symm.trans eXB
  have hS_add : InAdd U S := inAdd_directSummand ((RepIso.prodComm K S).trans e) hU'
  exact hXB_not (inAdd_of_iso eSXB hS_add)

/-- Composition of a coproduct morphism with a product morphism expands as a finite sum. -/
theorem piCoprod_comp_piMk {ι : Type} [Fintype ι] {A X : SpeciesRep hB₀}
    {F : ι → SpeciesRep hB₀} (g : ∀ t, RepHom (F t) X) (f : ∀ t, RepHom A (F t)) :
    (piCoprod g).comp (piMk f) = ∑ t : ι, (g t).comp (f t) := by
  ext i x; rw [RepHom.comp_apply, RepHom.apply_sum]
  change (∑ t : ι, ((g t).apply i).comp (LinearMap.proj (R := VertexField d i) t))
      (fun t ↦ (f t).apply i x) = _
  rw [LinearMap.sum_apply]; rfl

end Helpers

/-! ### 1. Minimal Left `add(U)`-Approximations -/

section LeftApprox

/-- A morphism `f : X → U'` is a left `add(U)`-approximation of `X` if `U' ∈ add(U)` and every
morphism `X → U` factors through `f`. -/
def IsLeftApprox (U X U' : SpeciesRep hB₀) (f : RepHom X U') : Prop :=
  InAdd U U' ∧ Function.Surjective (RepHom.preComp (W := U) f)

/-- Every morphism from `X` into `W ∈ add(U)` factors through a left `add(U)`-approximation. -/
theorem isLeftApprox_factor_inAdd {U X U' W : SpeciesRep hB₀} {f : RepHom X U'}
    (hf : IsLeftApprox U X U' f) (hW : InAdd U W) (h : RepHom X W) :
    ∃ g : RepHom U' W, g.comp f = h := by
  rcases hW with ⟨m, K, ⟨e⟩⟩
  have hcomp : ∀ t : Fin m, ∃ gt : RepHom U' U,
      gt.comp f = ((piProj (fun _ : Fin m ↦ U) t).comp (e.toHom.comp (prodInr K W))).comp h :=
    fun t ↦ hf.2 _
  choose gfam hgfam using hcomp
  let g : RepHom U' W := (prodSnd K W).comp (e.invHom.comp (piMk gfam))
  refine ⟨g, ?_⟩
  have hpi : (piMk gfam).comp f = e.toHom.comp ((prodInr K W).comp h) := by
    ext i x; funext t
    exact congr_arg (fun φ : RepHom X U ↦ φ.apply i x) (hgfam t)
  calc
    g.comp f = (prodSnd K W).comp (e.invHom.comp ((piMk gfam).comp f)) := by
      simp only [g, RepHom.comp_assoc]
    _ = (prodSnd K W).comp (e.invHom.comp (e.toHom.comp ((prodInr K W).comp h))) := by rw [hpi]
    _ = (prodSnd K W).comp (((e.invHom.comp e.toHom).comp (prodInr K W)).comp h) := by
      simp only [RepHom.comp_assoc]
    _ = ((prodSnd K W).comp (prodInr K W)).comp h := by
      rw [e.inv_comp, RepHom.id_comp, RepHom.comp_assoc]
    _ = h := by ext i x; rfl

/-- Witness of a minimal left `add(U)`-approximation of `X` (minimizing `tgt.totalDim`). -/
structure MinLeftApprox (U X : SpeciesRep hB₀) where
  /-- Target representation in `add(U)`. -/
  tgt : SpeciesRep hB₀
  /-- Minimal left `add(U)`-approximation morphism. -/
  hom : RepHom X tgt
  /-- Proof that `hom` is a left `add(U)`-approximation of `X`. -/
  approx : IsLeftApprox U X tgt hom
  /-- Minimality of `tgt.totalDim` among all left `add(U)`-approximations of `X`. -/
  minimal : ∀ (V : SpeciesRep hB₀) (g : RepHom X V),
    IsLeftApprox U X V g → tgt.totalDim ≤ V.totalDim

/-- Every representation `X` admits a minimal left `add(U)`-approximation. -/
theorem exists_minLeftApprox (U X : SpeciesRep hB₀) : Nonempty (MinLeftApprox U X) := by
  classical
  let P : ℕ → Prop := fun d ↦ ∃ (V : SpeciesRep hB₀) (g : RepHom X V),
    IsLeftApprox U X V g ∧ V.totalDim = d
  have hex : ∃ d, P d := by
    let b := Module.finBasis (ZMod 2) (RepHom X U)
    let r := Module.finrank (ZMod 2) (RepHom X U)
    let f : RepHom X (powRep U r) := piMk fun t ↦ b t
    refine ⟨(powRep U r).totalDim, powRep U r, f,
      ⟨inAdd_powRep (inAdd_self U) r, fun h ↦ ?_⟩, rfl⟩
    let g : RepHom (powRep U r) U :=
      piCoprod fun t : Fin r ↦ if b.repr h t = 0 then 0 else RepHom.id U
    refine ⟨g, ?_⟩
    change g.comp f = h
    have hsum : g.comp f = ∑ t : Fin r, (b.repr h t) • b t := by
      rw [piCoprod_comp_piMk]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      generalize b.repr h t = c
      have h01 : c = 0 ∨ c = 1 := match c with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
      rcases h01 with rfl | rfl
      · simp only [↓reduceIte, zero_smul, RepHom.zero_comp]
      · simp only [one_ne_zero, ↓reduceIte, one_smul, RepHom.id_comp]
    rw [hsum]; exact b.sum_repr h
  rcases Nat.find_spec hex with ⟨V, g, hg, hVdim⟩
  exact ⟨⟨V, g, hg, fun W h hW ↦ by rw [hVdim]; exact Nat.find_min' hex ⟨W, h, hW, rfl⟩⟩⟩

/-- If `M` is a minimal left `add(U)`-approximation of `X` and `Ext1(U, im f) = 0`, then no
nonzero direct summand of `coker f` lies in `add(U)`. -/
theorem minLeftApprox_coker_no_summand_inAdd {U X : SpeciesRep hB₀}
    (M : MinLeftApprox U X)
    (hExt : Subsingleton (RepExt1 U (Subrep.im M.hom).toRep))
    {S K : SpeciesRep hB₀} (hS_add : InAdd U S) (hS_ne : S.totalDim ≠ 0) :
    IsEmpty (RepIso (prodRep S K) (Subrep.im M.hom).quotRep) := by
  refine ⟨fun e ↦ ?_⟩
  let I := (Subrep.im M.hom).toRep
  let p := Subrep.toIm M.hom
  let j := (Subrep.im M.hom).incl
  let C := (Subrep.im M.hom).quotRep
  let q := (Subrep.im M.hom).quotMk
  have hse : ShortExact j q := ShortExact.ofSubrep (Subrep.im M.hom)
  let ιS : RepHom S C := e.toHom.comp (prodInl S K)
  let πS : RepHom C S := (prodFst S K).comp e.invHom
  have hπι : πS.comp ιS = RepHom.id S := by
    calc
      πS.comp ιS = (prodFst S K).comp ((e.invHom.comp e.toHom).comp (prodInl S K)) := by
        simp only [πS, ιS, RepHom.comp_assoc]
      _ = (prodFst S K).comp (prodInl S K) := by rw [e.inv_comp, RepHom.id_comp]
      _ = RepHom.id S := by ext i x; rfl
  have hExtSI : Subsingleton (RepExt1 S I) := inAdd_ext1_left hExt hS_add
  have hmem : ιS ∈ LinearMap.range (RepHom.postComp (U := S) q) := by
    rw [hse.range_postComp_hom_eq_ker_connCov S]; exact hExtSI.elim _ _
  rcases hmem with ⟨s, hs⟩
  let r : RepHom M.tgt S := πS.comp q
  have hrs : r.comp s = RepHom.id S :=
    (RepHom.comp_assoc πS q s).trans ((congr_arg πS.comp hs).trans hπι)
  have hr_epi : r.IsEpi := RepHom.isEpi_of_comp (hrs ▸ (RepHom.isIso_id S).2)
  have hse_r : ShortExact (Subrep.ker r).incl r := ShortExact.ofKer r hr_epi
  let V := (Subrep.ker r).toRep
  have eSplit : RepIso (prodRep V S) M.tgt := hse_r.isoProdOfSplitsRight s hrs
  have hrf : r.comp M.hom = 0 := by
    calc
      r.comp M.hom = r.comp (j.comp p) := congr_arg r.comp (Subrep.incl_comp_toIm M.hom).symm
      _ = πS.comp ((q.comp j).comp p) := by simp only [r, RepHom.comp_assoc]
      _ = 0 := by rw [hse.comp_eq_zero, RepHom.zero_comp, RepHom.comp_zero]
  have hmem_f : M.hom ∈ LinearMap.range (RepHom.postComp (U := X) (Subrep.ker r).incl) := by
    rw [hse_r.range_postComp_hom_eq_ker X]; exact hrf
  rcases hmem_f with ⟨f', hf'⟩
  have hV_add : InAdd U V := inAdd_directSummand ((RepIso.prodComm S V).trans eSplit) M.approx.1
  have hV_approx : IsLeftApprox U X V f' := ⟨hV_add, fun h ↦ by
    rcases M.approx.2 h with ⟨g, hg⟩
    refine ⟨g.comp (Subrep.ker r).incl, ?_⟩
    change (g.comp (Subrep.ker r).incl).comp f' = h; rw [RepHom.comp_assoc]
    have hf'eq : (Subrep.ker r).incl.comp f' = M.hom := hf'; rw [hf'eq]; exact hg⟩
  have hle := M.minimal V f' hV_approx
  have hdim : M.tgt.totalDim = V.totalDim + S.totalDim := by
    rw [← eSplit.totalDim_eq, totalDim_prodRep]
  omega

end LeftApprox

/-! ### 2. Minimal Left Universal Extension of Non-Bongartz Complements -/

namespace SupportTilt

section UnivExtHelper

/-- Any indecomposable complement `Y ∈ C_{Q_k}` of `(U_k, Q_k)` outside `add(U_k)` not iso
to `X_B = bongartzComp T k` fits into a minimal left universal extension
`0 → X_B^{\oplus s} → Z → Y → 0` with `s ≠ 0`, `Z ∈ add(U_k)`, `connContra X_B` bij. -/
theorem exists_univExt_inAdd_of_nonIso_bongartz
    (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (k : Fin n) {Y : SpeciesRep hB₀}
    (hY : IsIndec Y) (hYQ : InSubcat (T.restQ k) Y)
    (hYnot : ¬ InAdd (T.restRep k) Y)
    (hUY : Subsingleton (RepExt1 (T.restRep k) Y))
    (hYU : Subsingleton (RepExt1 Y (T.restRep k)))
    (hYY : Subsingleton (RepExt1 Y Y))
    (hne : IsEmpty (RepIso Y (bongartzComp hB₀ hacyc T k))) :
    ∃ (s : ℕ) (Z : SpeciesRep hB₀)
      (ι : RepHom (powRep (bongartzComp hB₀ hacyc T k) s) Z)
      (π : RepHom Z Y) (hse : ShortExact ι π),
      s ≠ 0 ∧ InAdd (T.restRep k) Z ∧
        Function.Bijective (hse.connContra (bongartzComp hB₀ hacyc T k)) := by
  let Q := T.restQ k
  let U := T.restRep k
  let X_B := bongartzComp hB₀ hacyc T k
  have hXB : IsIndec X_B := bongartzComp_indec hB₀ hacyc T k
  have hXB_not : ¬ InAdd U X_B := bongartzComp_not_inAdd hB₀ hacyc T k
  have hXB_Q : InSubcat Q X_B := bongartzComp_inSubcat hB₀ hacyc T k
  have hUXB : Subsingleton (RepExt1 U X_B) := restRep_ext1_bongartzComp hB₀ hacyc T k
  have hXBU : Subsingleton (RepExt1 X_B U) := bongartzComp_ext1_restRep hB₀ hacyc T k
  have hXBXB : Subsingleton (RepExt1 X_B X_B) := bongartzComp_ext1_self hB₀ hacyc T k
  have hXBY : Subsingleton (RepExt1 X_B Y) :=
    bongartzComp_ext1_of_inSubcat hB₀ hacyc T k hYQ hUY
  have hYXB_ne : ¬ Subsingleton (RepExt1 Y X_B) := fun hsub ↦ by
    rcases iso_bongartzComp_of_ext1_zero hB₀ hacyc T k hY hYQ hYnot hUY hYU hYY hsub with ⟨e⟩
    exact hne.false e
  have hHomYXB : Subsingleton (RepHom Y X_B) := by
    refine ⟨fun φ₁ φ₂ ↦ sub_eq_zero.mp ?_⟩
    by_contra hne0
    rcases happelRingel_mono_or_epi hY hXB hXBY (φ₁ - φ₂) hne0 with hm | he
    · exact hYXB_ne (ShortExact.ext1_subsingleton_of_mono (φ₁ - φ₂) hm X_B hXBXB)
    · exact hYXB_ne (ShortExact.ext1_subsingleton_of_epi (φ₁ - φ₂) he Y hYY)
  rcases exists_minUnivExt_left (Y := Y) (hXB.end_exists_leftInv hXBXB)
    with ⟨s, Z, ι, π, hse, hbij⟩
  have hs0 : s ≠ 0 := by
    intro hs; subst hs; apply hYXB_ne
    have h0 : Subsingleton (RepHom (powRep X_B 0) X_B) :=
      (homPiLeft (fun _ : Fin 0 ↦ X_B) X_B).toEquiv.subsingleton_congr.mpr inferInstance
    exact (Equiv.ofBijective _ hbij).subsingleton_congr.mp h0
  have hZQ : InSubcat Q Z := inSubcat_shortExact_mid hse (inSubcat_piRep fun _ ↦ hXB_Q) hYQ
  have hUZ : Subsingleton (RepExt1 U Z) :=
    hse.ext1_middle_subsingleton_right U
      (inAdd_ext1_right hUXB (inAdd_powRep (inAdd_self X_B) s)) hUY
  have hZU : Subsingleton (RepExt1 Z U) :=
    hse.ext1_middle_subsingleton_left U
      (inAdd_ext1_left hXBU (inAdd_powRep (inAdd_self X_B) s)) hYU
  have hXBZ : Subsingleton (RepExt1 X_B Z) :=
    hse.ext1_middle_subsingleton_right X_B
      (inAdd_ext1_right hXBXB (inAdd_powRep (inAdd_self X_B) s)) hXBY
  have hZXB : Subsingleton (RepExt1 Z X_B) := by
    refine ⟨fun η₁ η₂ ↦ ?_⟩
    have hXsXB : Subsingleton (RepExt1 (powRep X_B s) X_B) :=
      inAdd_ext1_left hXBXB (inAdd_powRep (inAdd_self X_B) s)
    have hmem : η₁ - η₂ ∈ LinearMap.range (RepExt1.preComp (W := X_B) π) := by
      rw [hse.range_preComp_ext1_eq_ker X_B]; exact hXsXB.elim _ _
    rcases hmem with ⟨θ, hθ⟩
    rcases hbij.2 θ with ⟨g, hg⟩
    have hπθ : RepExt1.preComp π θ = 0 := by
      rw [← hg]
      have hmem2 : hse.connContra X_B g ∈ LinearMap.ker (RepExt1.preComp (W := X_B) π) := by
        rw [← hse.range_connContra_eq_ker_preComp X_B]; exact ⟨g, rfl⟩
      exact LinearMap.mem_ker.mp hmem2
    rw [hπθ] at hθ; exact sub_eq_zero.mp hθ.symm
  have hZY : Subsingleton (RepExt1 Z Y) :=
    hse.ext1_middle_subsingleton_left Y
      (inAdd_ext1_left hXBY (inAdd_powRep (inAdd_self X_B) s)) hYY
  have hZZ : Subsingleton (RepExt1 Z Z) :=
    hse.ext1_middle_subsingleton_right Z
      (inAdd_ext1_right hZXB (inAdd_powRep (inAdd_self X_B) s)) hZY
  have hZ_add : InAdd U Z := by
    rcases exists_indec_decomp Z with ⟨m, F, hF, ⟨eF⟩⟩
    refine inAdd_of_iso eF.symm (inAdd_piRep fun t ↦ ?_)
    by_contra ht_not
    cases m with
    | zero => exact Fin.elim0 t
    | succ m' =>
      let K := piRep fun u : Fin m' ↦ F (t.succAbove u)
      let eSplit : RepIso (prodRep (F t) K) Z := (RepIso.piSplitAt F t).symm.trans eF.symm
      have hSub : InAdd Z (F t) :=
        inAdd_directSummand ((RepIso.prodComm K (F t)).trans eSplit) (inAdd_self Z)
      have hIso : Nonempty (RepIso (F t) X_B) :=
        T.rigid_complement_iso_of_mutual k (hF t) hXB
          (inAdd_inSubcat hZQ hSub) hXB_Q ht_not hXB_not
          (inAdd_ext1_right hUZ hSub) (inAdd_ext1_left hZU hSub)
          hUXB hXBU (inAdd_ext1_left (inAdd_ext1_right hZZ hSub) hSub) hXBXB
          (inAdd_ext1_left hZXB hSub) (inAdd_ext1_right hXBZ hSub)
      rcases hIso with ⟨eFt⟩
      let pZ : RepHom Z X_B := eFt.toHom.comp ((prodFst (F t) K).comp eSplit.invHom)
      let sZ : RepHom X_B Z := eSplit.toHom.comp ((prodInl (F t) K).comp eFt.invHom)
      have hpZsZ : pZ.comp sZ = RepHom.id X_B := by
        calc
          pZ.comp sZ = eFt.toHom.comp (((prodFst (F t) K).comp
              ((eSplit.invHom.comp eSplit.toHom).comp (prodInl (F t) K))).comp eFt.invHom) := by
            simp only [pZ, sZ, RepHom.comp_assoc]
          _ = eFt.toHom.comp (((prodFst (F t) K).comp (prodInl (F t) K)).comp eFt.invHom) := by
            rw [eSplit.inv_comp, RepHom.id_comp]
          _ = eFt.toHom.comp eFt.invHom := by
            have h1 : (prodFst (F t) K).comp (prodInl (F t) K) = RepHom.id (F t) := by
              ext i x; rfl
            rw [h1, RepHom.id_comp]
          _ = RepHom.id X_B := eFt.comp_inv
      have hpZι : pZ.comp ι = 0 := by
        have hmem : pZ.comp ι ∈ LinearMap.ker (hse.connContra X_B) := by
          rw [← hse.range_preComp_hom_eq_ker_connContra X_B]; exact ⟨pZ, rfl⟩
        exact hbij.1 ((LinearMap.mem_ker.mp hmem).trans (map_zero _).symm)
      have hmem2 : pZ ∈ LinearMap.range (RepHom.preComp (W := X_B) π) := by
        rw [hse.range_preComp_hom_eq_ker X_B]; exact hpZι
      rcases hmem2 with ⟨h, hh⟩
      have hpZ0 : pZ = 0 := by rw [← hh, hHomYXB.elim h 0]; exact RepHom.zero_comp π
      rw [hpZ0, RepHom.zero_comp] at hpZsZ
      exact id_ne_zero_of_totalDim_ne_zero hXB.1 hpZsZ.symm
  exact ⟨s, Z, ι, π, hse, hs0, hZ_add, hbij⟩

end UnivExtHelper

/-! ### 3. Exchange Dichotomy: Case A and Case B -/

section ExchangeCases

/-- Case A exchange witness: `0 → X_B → U' → X_R → 0` exact with `U' ∈ add(U_k)` and `X_R`
the unique indecomposable non-Bongartz complement in `C_{Q_k}`. -/
structure CaseAWitness (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (k : Fin n) where
  /-- Middle term in `add(U_k)`. -/
  U' : SpeciesRep hB₀
  /-- Unique non-Bongartz indecomposable complement in `C_{Q_k}`. -/
  XR : SpeciesRep hB₀
  /-- Exchange monomorphism `X_B → U'`. -/
  f : RepHom (bongartzComp hB₀ hacyc T k) U'
  /-- Exchange epimorphism `U' → XR`. -/
  q : RepHom U' XR
  /-- Membership of the middle term `U'` in `add(U_k)`. -/
  hU'_add : InAdd (T.restRep k) U'
  /-- Exactness of the Case A exchange sequence `0 → X_B → U' → XR → 0`. -/
  hse : ShortExact f q
  /-- Indecomposability of the non-Bongartz complement `XR`. -/
  hindec : IsIndec XR
  /-- Membership of `XR` in the subcategory `C_{Q_k}`. -/
  hQ : InSubcat (T.restQ k) XR
  /-- `XR` does not lie in `add(U_k)`. -/
  hnotAdd : ¬ InAdd (T.restRep k) XR
  /-- `XR` is not isomorphic to the Bongartz complement `X_B`. -/
  hneXB : IsEmpty (RepIso XR (bongartzComp hB₀ hacyc T k))
  /-- `Ext1(U_k, XR) = 0`. -/
  hU_XR : Subsingleton (RepExt1 (T.restRep k) XR)
  /-- `Ext1(XR, U_k) = 0`. -/
  hXR_U : Subsingleton (RepExt1 XR (T.restRep k))
  /-- Self-rigidity `Ext1(XR, XR) = 0`. -/
  hXR_XR : Subsingleton (RepExt1 XR XR)
  /-- Equality of `ZMod 2`-endomorphism dimensions `dim End(XR) = dim End(X_B)`. -/
  hend : Module.finrank (ZMod 2) (RepHom XR XR) =
    Module.finrank (ZMod 2) (RepHom (bongartzComp hB₀ hacyc T k) (bongartzComp hB₀ hacyc T k))
  /-- No vertex outside `Q_k` annihilates `U_k`. -/
  hno_vanish : ∀ v, v ∉ T.restQ k → ¬ Subsingleton ((T.restRep k).space v)
  /-- Uniqueness of `XR` among indecomposable rigid complements non-isomorphic to `X_B`. -/
  huniq : ∀ Y : SpeciesRep hB₀, IsIndec Y → InSubcat (T.restQ k) Y →
    ¬ InAdd (T.restRep k) Y →
    Subsingleton (RepExt1 (T.restRep k) Y) →
    Subsingleton (RepExt1 Y (T.restRep k)) →
    Subsingleton (RepExt1 Y Y) →
    IsEmpty (RepIso Y (bongartzComp hB₀ hacyc T k)) →
    Nonempty (RepIso Y XR)

/-- Case B exchange witness: `0 → relProjRep Q_k v₀ → X_B → U' → 0` exact with
`U' ∈ add(U_k)`, `v₀ ∉ Q_k` the unique vertex annihilating `U_k`, `dim End(X_B) = d v₀`,
and no non-Bongartz indecomposable representation complement. -/
structure CaseBWitness (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (k : Fin n) where
  /-- Unique vertex outside `Q_k` annihilating `U_k`. -/
  v₀ : Fin n
  /-- Proof that `v₀ ∉ Q_k`. -/
  hv₀ : v₀ ∉ T.restQ k
  /-- Vanishing of `U_k` at vertex `v₀`. -/
  hU0 : Subsingleton ((T.restRep k).space v₀)
  /-- Quotient representation in `add(U_k)`. -/
  U' : SpeciesRep hB₀
  /-- Monomorphism from `relProjRep Q_k v₀` into `X_B`. -/
  ι : RepHom (relProjRep hB₀ hacyc (T.restQ k) v₀) (bongartzComp hB₀ hacyc T k)
  /-- Epimorphism from `X_B` onto `U'`. -/
  f : RepHom (bongartzComp hB₀ hacyc T k) U'
  /-- Membership of the quotient `U'` in `add(U_k)`. -/
  hU'_add : InAdd (T.restRep k) U'
  /-- Exactness of the Case B exchange sequence `0 → relProjRep Q_k v₀ → X_B → U' → 0`. -/
  hse : ShortExact ι f
  /-- Identification `dim End(X_B) = (d v₀).toNat`. -/
  hend : Module.finrank (ZMod 2)
      (RepHom (bongartzComp hB₀ hacyc T k) (bongartzComp hB₀ hacyc T k)) = (d v₀).toNat
  /-- Nonexistence of any non-Bongartz indecomposable rigid representation complement. -/
  hno_comp : ∀ Y : SpeciesRep hB₀, IsIndec Y → InSubcat (T.restQ k) Y →
    ¬ InAdd (T.restRep k) Y →
    Subsingleton (RepExt1 (T.restRep k) Y) →
    Subsingleton (RepExt1 Y (T.restRep k)) →
    Subsingleton (RepExt1 Y Y) →
    IsEmpty (RepIso Y (bongartzComp hB₀ hacyc T k)) → False

/-- A non-epimorphic minimal left `add(U_k)`-approximation of `X_B` produces a Case A witness. -/
theorem exists_caseA_of_not_epi (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (k : Fin n)
    (M : MinLeftApprox (T.restRep k) (bongartzComp hB₀ hacyc T k))
    (hnepi : ¬ M.hom.IsEpi) :
    Nonempty (CaseAWitness hB₀ hacyc T k) := by
  let Q := T.restQ k
  let U := T.restRep k
  let X_B := bongartzComp hB₀ hacyc T k
  let U' := M.tgt
  let f := M.hom
  let I := (Subrep.im f).toRep
  let p := Subrep.toIm f
  let j := (Subrep.im f).incl
  let C := (Subrep.im f).quotRep
  let q := (Subrep.im f).quotMk
  have hse_jq : ShortExact j q := ShortExact.ofSubrep (Subrep.im f)
  have hXB : IsIndec X_B := bongartzComp_indec hB₀ hacyc T k
  have hXB_Q : InSubcat Q X_B := bongartzComp_inSubcat hB₀ hacyc T k
  have hXB_not : ¬ InAdd U X_B := bongartzComp_not_inAdd hB₀ hacyc T k
  have hUXB : Subsingleton (RepExt1 U X_B) := restRep_ext1_bongartzComp hB₀ hacyc T k
  have hXBU : Subsingleton (RepExt1 X_B U) := bongartzComp_ext1_restRep hB₀ hacyc T k
  have hXBXB : Subsingleton (RepExt1 X_B X_B) := bongartzComp_ext1_self hB₀ hacyc T k
  have hUU : Subsingleton (RepExt1 U U) := T.restRep_rigid k
  have hU'_Q : InSubcat Q U' := inAdd_inSubcat (T.restRep_inSubcat k) M.approx.1
  have hCQ : InSubcat Q C := inSubcat_of_epi hse_jq.epi hU'_Q
  have hC_ne : C.totalDim ≠ 0 := by
    intro h0; apply hnepi
    have hCs := (totalDim_eq_zero_iff C).mp h0
    intro i y
    have hy : y ∈ LinearMap.range (j.apply i) := by rw [hse_jq.exact i]; exact (hCs i).elim _ _
    rcases hy with ⟨v, hv⟩
    rcases Subrep.toIm_isEpi f i v with ⟨x, hx⟩
    exact ⟨x, by change j.apply i ((Subrep.toIm f).apply i x) = y; rw [hx, hv]⟩
  have hUI : Subsingleton (RepExt1 U I) :=
    ShortExact.ext1_subsingleton_of_epi p (Subrep.toIm_isEpi f) U hUXB
  have hXBI : Subsingleton (RepExt1 X_B I) :=
    ShortExact.ext1_subsingleton_of_epi p (Subrep.toIm_isEpi f) X_B hXBXB
  have hIU : Subsingleton (RepExt1 I U) :=
    ShortExact.ext1_subsingleton_of_mono j (Subrep.im f).incl_isMono U
      (inAdd_ext1_left hUU M.approx.1)
  have hUC : Subsingleton (RepExt1 U C) :=
    ShortExact.ext1_subsingleton_of_epi q hse_jq.epi U (inAdd_ext1_right hUU M.approx.1)
  have hXBC : Subsingleton (RepExt1 X_B C) :=
    ShortExact.ext1_subsingleton_of_epi q hse_jq.epi X_B (inAdd_ext1_right hXBU M.approx.1)
  have hCU : Subsingleton (RepExt1 C U) := by
    refine ⟨fun η₁ η₂ ↦ ?_⟩
    have hU'U : Subsingleton (RepExt1 U' U) := inAdd_ext1_left hUU M.approx.1
    have hmem : η₁ - η₂ ∈ LinearMap.range (hse_jq.connContra U) := by
      rw [hse_jq.range_connContra_eq_ker_preComp U]; exact hU'U.elim _ _
    rcases hmem with ⟨h, hh⟩
    rcases M.approx.2 (h.comp p) with ⟨g, hg⟩
    have hgj : g.comp j = h := by
      ext i v
      rcases Subrep.toIm_isEpi f i v with ⟨x, rfl⟩
      exact congr_arg (fun φ : RepHom X_B U ↦ φ.apply i x) hg
    have h0 : hse_jq.connContra U h = 0 := by
      have hker : h ∈ LinearMap.ker (hse_jq.connContra U) := by
        rw [← hse_jq.range_preComp_hom_eq_ker_connContra U]; exact ⟨g, hgj⟩
      exact LinearMap.mem_ker.mp hker
    rw [h0] at hh; exact sub_eq_zero.mp hh.symm
  have hCC : Subsingleton (RepExt1 C C) :=
    ShortExact.ext1_subsingleton_of_epi q hse_jq.epi C (inAdd_ext1_right hCU M.approx.1)
  rcases exists_indec_decomp C with ⟨m, F, hF, ⟨eF⟩⟩
  have hm0 : m ≠ 0 := by
    intro hm; subst hm; apply hC_ne; rw [eF.totalDim_eq, totalDim_piRep]; simp
  let t0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
  let Y := F t0
  have hF_sub : ∀ t : Fin m, InAdd C (F t) := fun t ↦ by
    cases m with
    | zero => exact Fin.elim0 t
    | succ m' =>
      have es : RepIso (prodRep (piRep fun u : Fin m' ↦ F (t.succAbove u)) (F t)) C :=
        (RepIso.prodComm _ _).trans ((RepIso.piSplitAt F t).symm.trans eF.symm)
      exact inAdd_directSummand es (inAdd_self C)
  have hF_not : ∀ t : Fin m, ¬ InAdd U (F t) := fun t ht ↦ by
    cases m with
    | zero => exact Fin.elim0 t
    | succ m' =>
      have es : RepIso (prodRep (F t) (piRep fun u : Fin m' ↦ F (t.succAbove u))) C :=
        (RepIso.piSplitAt F t).symm.trans eF.symm
      exact (minLeftApprox_coker_no_summand_inAdd M hUI ht (hF t).1).false es
  have hF_iso : ∀ t : Fin m, Nonempty (RepIso (F t) Y) := fun t ↦
    T.rigid_complement_iso_of_mutual k (hF t) (hF t0)
      (inAdd_inSubcat hCQ (hF_sub t)) (inAdd_inSubcat hCQ (hF_sub t0))
      (hF_not t) (hF_not t0)
      (inAdd_ext1_right hUC (hF_sub t)) (inAdd_ext1_left hCU (hF_sub t))
      (inAdd_ext1_right hUC (hF_sub t0)) (inAdd_ext1_left hCU (hF_sub t0))
      (inAdd_ext1_left (inAdd_ext1_right hCC (hF_sub t)) (hF_sub t))
      (inAdd_ext1_left (inAdd_ext1_right hCC (hF_sub t0)) (hF_sub t0))
      (inAdd_ext1_left (inAdd_ext1_right hCC (hF_sub t0)) (hF_sub t))
      (inAdd_ext1_left (inAdd_ext1_right hCC (hF_sub t)) (hF_sub t0))
  let et : ∀ t : Fin m, RepIso (F t) Y := fun t ↦ Classical.choice (hF_iso t)
  let eC : RepIso C (powRep Y m) := eF.trans
    { toHom := piMk fun t ↦ (et t).toHom.comp (piProj F t)
      invHom := piMk fun t ↦ (et t).invHom.comp (piProj (fun _ : Fin m ↦ Y) t)
      inv_comp := by
        ext i x; funext t
        change ((et t).invHom.comp (et t).toHom).apply i (x t) = x t; rw [(et t).inv_comp]; rfl
      comp_inv := by
        ext i y; funext t
        change ((et t).toHom.comp (et t).invHom).apply i (y t) = y t; rw [(et t).comp_inv]; rfl }
  have hY_neXB : IsEmpty (RepIso Y X_B) := ⟨fun eYXB ↦ by
    have hCI : Subsingleton (RepExt1 C I) := by
      have hYI : Subsingleton (RepExt1 Y I) :=
        (eYXB.ext1EquivLeft I).toEquiv.subsingleton_congr.mp hXBI
      have hPow : Subsingleton (RepExt1 (powRep Y m) I) :=
        inAdd_ext1_left hYI (inAdd_powRep (inAdd_self Y) m)
      exact (eC.ext1EquivLeft I).toEquiv.subsingleton_congr.mp hPow
    rcases hse_jq.splits_right_iff_extClass_eq_zero.mpr (hCI.elim _ _) with ⟨s, hs⟩
    have hC_add : InAdd U C := inAdd_directSummand (hse_jq.isoProdOfSplitsRight s hs) M.approx.1
    exact hF_not t0 (inAdd_trans hC_add (hF_sub t0))⟩
  rcases exists_univExt_inAdd_of_nonIso_bongartz hB₀ hacyc T k
      (hF t0) (inAdd_inSubcat hCQ (hF_sub t0)) (hF_not t0)
      (inAdd_ext1_right hUC (hF_sub t0)) (inAdd_ext1_left hCU (hF_sub t0))
      (inAdd_ext1_left (inAdd_ext1_right hCC (hF_sub t0)) (hF_sub t0)) hY_neXB
    with ⟨s, Z, ι, πZ, hseZ, hs0, hZ_add, hbijZ⟩
  have hf_mono : f.IsMono := by
    let s0 : Fin s := ⟨0, Nat.pos_of_ne_zero hs0⟩
    let ι0 : RepHom X_B Z := ι.comp (piIncl (fun _ : Fin s ↦ X_B) s0)
    have hι0_mono : ι0.IsMono :=
      RepHom.isMono_comp hseZ.mono (piIncl_isMono (fun _ : Fin s ↦ X_B) s0)
    rcases isLeftApprox_factor_inAdd M.approx hZ_add ι0 with ⟨g, hg⟩
    exact isMono_of_comp (hg.symm ▸ hι0_mono)
  have hse_fq : ShortExact f q :=
    { mono := hf_mono, epi := hse_jq.epi
      exact := fun i ↦ (Submodule.ker_mkQ ((Subrep.im f).sub i)).symm }
  have hpre_f_zero : ∀ h : RepHom U' X_B, h.comp f = 0 := fun h ↦ by
    by_contra hne0
    rcases hXB.end_exists_leftInv hXBXB (h.comp f) hne0 with ⟨u, hu⟩
    have hsplit : (u.comp h).comp f = RepHom.id X_B := by rw [RepHom.comp_assoc]; exact hu
    exact hXB_not (inAdd_trans M.approx.1 (inAdd_of_splitMono hsplit))
  have hconn_bij : Function.Bijective (hse_fq.connContra X_B) := by
    refine ⟨?_, fun η ↦ ?_⟩
    · rw [← LinearMap.ker_eq_bot, ← hse_fq.range_preComp_hom_eq_ker_connContra X_B,
        Submodule.eq_bot_iff]
      rintro _ ⟨h, rfl⟩; exact hpre_f_zero h
    · have hU'XB : Subsingleton (RepExt1 U' X_B) := inAdd_ext1_left hUXB M.approx.1
      have hmem : η ∈ LinearMap.range (hse_fq.connContra X_B) := by
        rw [hse_fq.range_connContra_eq_ker_preComp X_B]; exact hU'XB.elim _ _
      exact hmem
  have hdim_eq1 : Module.finrank (ZMod 2) (RepHom X_B X_B) =
      Module.finrank (ZMod 2) (RepExt1 C X_B) :=
    (LinearEquiv.ofBijective _ hconn_bij).finrank_eq
  have hdim_eq2 : Module.finrank (ZMod 2) (RepExt1 C X_B) =
      m * Module.finrank (ZMod 2) (RepExt1 Y X_B) := by
    rw [(eC.ext1EquivLeft X_B).symm.finrank_eq, finrank_ext1_powRep_left]
  have hdim_eq3 : Module.finrank (ZMod 2) (RepExt1 Y X_B) =
      s * Module.finrank (ZMod 2) (RepHom X_B X_B) := by
    rw [← (LinearEquiv.ofBijective _ hbijZ).finrank_eq, finrank_hom_powRep_left]
  have hpos_end : 0 < Module.finrank (ZMod 2) (RepHom X_B X_B) :=
    finrank_end_pos_of_totalDim_ne_zero hXB.1
  have hms : m * s = 1 := by
    have hmul : 1 * Module.finrank (ZMod 2) (RepHom X_B X_B) =
        (m * s) * Module.finrank (ZMod 2) (RepHom X_B X_B) := by
      rw [one_mul, mul_assoc, ← hdim_eq3, ← hdim_eq2, ← hdim_eq1]
    exact (Nat.mul_right_cancel hpos_end hmul).symm
  have hm1 : m = 1 := Nat.eq_one_of_mul_eq_one_right hms
  have hC_isoY : RepIso C Y := by subst hm1; exact eC.trans (RepIso.piFinOne Y)
  have hC_indec : IsIndec C := IsIndec.of_iso (hF t0) hC_isoY.symm
  have hC_notAdd : ¬ InAdd U C := fun hCadd ↦ hF_not t0 (inAdd_of_iso hC_isoY hCadd)
  have hC_neXB : IsEmpty (RepIso C X_B) := ⟨fun e ↦ hY_neXB.false (hC_isoY.symm.trans e)⟩
  have hpost_q_zero : ∀ h : RepHom C U', q.comp h = 0 := fun h ↦ by
    by_contra hne0
    have hiso := hC_indec.end_isIso_of_ne_zero hCC hne0
    let sR : RepHom C U' := h.comp hiso.toRepIso.invHom
    have hqsR : q.comp sR = RepHom.id C :=
      (RepHom.comp_assoc q h hiso.toRepIso.invHom).symm.trans hiso.toRepIso.comp_inv
    exact hC_notAdd (inAdd_directSummand (hse_fq.isoProdOfSplitsRight sR hqsR) M.approx.1)
  have hconnC_bij : Function.Bijective (hse_fq.connCov C) := by
    refine ⟨?_, fun η ↦ ?_⟩
    · rw [← LinearMap.ker_eq_bot, ← hse_fq.range_postComp_hom_eq_ker_connCov C,
        Submodule.eq_bot_iff]
      rintro _ ⟨h, rfl⟩; exact hpost_q_zero h
    · have hCU' : Subsingleton (RepExt1 C U') := inAdd_ext1_right hCU M.approx.1
      have hmem : η ∈ LinearMap.range (hse_fq.connCov C) := by
        rw [hse_fq.range_connCov_eq_ker_postComp C]; exact hCU'.elim _ _
      exact hmem
  have hend : Module.finrank (ZMod 2) (RepHom C C) =
      Module.finrank (ZMod 2) (RepHom X_B X_B) := by
    rw [(LinearEquiv.ofBijective _ hconnC_bij).finrank_eq, hdim_eq1]
  have hno_vanish : ∀ v, v ∉ Q → ¬ Subsingleton (U.space v) := fun v hv hUv ↦ by
    have hU'v : Subsingleton (U'.space v) :=
      inAdd_inSubcat (Q := {v}) (fun q hq ↦ by simpa [Finset.mem_singleton.mp hq] using hUv)
        M.approx.1 v (Finset.mem_singleton_self v)
    have hXBv : Subsingleton (X_B.space v) :=
      inSubcat_of_mono hf_mono (Q := {v})
        (fun q hq ↦ by simpa [Finset.mem_singleton.mp hq] using hU'v)
        v (Finset.mem_singleton_self v)
    exact T.complement_nontrivial_at_vanishing k hv hUv hXB hXB_Q hXB_not hUXB hXBU hXBXB hXBv
  have huniq : ∀ Y' : SpeciesRep hB₀, IsIndec Y' → InSubcat Q Y' → ¬ InAdd U Y' →
      Subsingleton (RepExt1 U Y') → Subsingleton (RepExt1 Y' U) →
      Subsingleton (RepExt1 Y' Y') → IsEmpty (RepIso Y' X_B) →
      Nonempty (RepIso Y' C) := fun Y' hY' hY'Q hY'not hUY' hY'U hY'Y' hY'neXB ↦ by
    rcases exists_univExt_inAdd_of_nonIso_bongartz hB₀ hacyc T k
        hY' hY'Q hY'not hUY' hY'U hY'Y' hY'neXB
      with ⟨s', Z', ι', π', hse', _, hZ'_add, _⟩
    have hY'C : Subsingleton (RepExt1 Y' C) :=
      ShortExact.ext1_subsingleton_of_epi q hse_fq.epi Y' (inAdd_ext1_right hY'U M.approx.1)
    have hCY' : Subsingleton (RepExt1 C Y') :=
      ShortExact.ext1_subsingleton_of_epi π' hse'.epi C (inAdd_ext1_right hCU hZ'_add)
    exact T.rigid_complement_iso_of_mutual k hY' hC_indec hY'Q hCQ hY'not hC_notAdd
      hUY' hY'U hUC hCU hY'Y' hCC hY'C hCY'
  exact ⟨{
    U' := U', XR := C, f := f, q := q, hU'_add := M.approx.1, hse := hse_fq,
    hindec := hC_indec, hQ := hCQ, hnotAdd := hC_notAdd, hneXB := hC_neXB,
    hU_XR := hUC, hXR_U := hCU, hXR_XR := hCC, hend := hend,
    hno_vanish := hno_vanish, huniq := huniq }⟩

/-- An epimorphic minimal left `add(U_k)`-approximation of `X_B` produces a Case B witness. -/
theorem exists_caseB_of_epi (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (k : Fin n)
    (M : MinLeftApprox (T.restRep k) (bongartzComp hB₀ hacyc T k))
    (hepi : M.hom.IsEpi) :
    Nonempty (CaseBWitness hB₀ hacyc T k) := by
  let Q := T.restQ k
  let U := T.restRep k
  let X_B := bongartzComp hB₀ hacyc T k
  let U' := M.tgt
  let f := M.hom
  let K := (Subrep.ker f).toRep
  let ι := (Subrep.ker f).incl
  have hse_Kf : ShortExact ι f :=
    { mono := (Subrep.ker f).incl_isMono, epi := hepi
      exact := fun i ↦ by
        change LinearMap.range (LinearMap.ker (f.apply i)).subtype = LinearMap.ker (f.apply i)
        exact Submodule.range_subtype _ }
  have hXB : IsIndec X_B := bongartzComp_indec hB₀ hacyc T k
  have hXB_Q : InSubcat Q X_B := bongartzComp_inSubcat hB₀ hacyc T k
  have hXB_not : ¬ InAdd U X_B := bongartzComp_not_inAdd hB₀ hacyc T k
  have hUXB : Subsingleton (RepExt1 U X_B) := restRep_ext1_bongartzComp hB₀ hacyc T k
  have hXBU : Subsingleton (RepExt1 X_B U) := bongartzComp_ext1_restRep hB₀ hacyc T k
  have hXBXB : Subsingleton (RepExt1 X_B X_B) := bongartzComp_ext1_self hB₀ hacyc T k
  have hUU : Subsingleton (RepExt1 U U) := T.restRep_rigid k
  have hK_ne : K.totalDim ≠ 0 := by
    intro h0
    have hKs := (totalDim_eq_zero_iff K).mp h0
    have hf_mono : f.IsMono := fun i x y hxy ↦ by
      have hmem : x - y ∈ (Subrep.ker f).sub i := by
        change f.apply i (x - y) = 0; rw [map_sub, hxy, sub_self]
      have hz : (⟨x - y, hmem⟩ : K.space i) = 0 := (hKs i).elim _ _
      exact sub_eq_zero.mp (congr_arg Subtype.val hz)
    have eIso : RepIso X_B U' := RepIso.ofBijective f hf_mono hepi
    exact hXB_not (inAdd_of_iso eIso.symm M.approx.1)
  have hKQ : InSubcat Q K := inSubcat_of_mono hse_Kf.mono hXB_Q
  have hHomKU : Subsingleton (RepHom K U) := by
    refine ⟨fun φ₁ φ₂ ↦ ?_⟩
    have hU'U : Subsingleton (RepExt1 U' U) := inAdd_ext1_left hUU M.approx.1
    have hmem : φ₁ - φ₂ ∈ LinearMap.range (RepHom.preComp (W := U) ι) := by
      rw [hse_Kf.range_preComp_hom_eq_ker_connContra U]; exact hU'U.elim _ _
    rcases hmem with ⟨h, hh⟩
    rcases M.approx.2 h with ⟨g, hg⟩
    have hgf : g.comp f = h := hg
    have hhi : h.comp ι = φ₁ - φ₂ := hh
    have h0 : h.comp ι = 0 := by
      rw [← hgf, RepHom.comp_assoc, hse_Kf.comp_eq_zero, RepHom.comp_zero]
    rw [h0] at hhi; exact sub_eq_zero.mp hhi.symm
  let W := bongartzWitness hB₀ hacyc T k
  let eW : RepIso (prodRep X_B W.K) W.E := Classical.choice W.hsplit
  let jB : RepHom X_B W.E := eW.toHom.comp (prodInl X_B W.K)
  have hjB_mono : jB.IsMono :=
    RepHom.isMono_comp (fun i ↦ (eW.toLinearEquiv i).injective) (prodInl_isMono X_B W.K)
  have hHomKUr : Subsingleton (RepHom K (powRep U W.r)) :=
    inAdd_hom_right hHomKU (inAdd_powRep (inAdd_self U) W.r)
  have hmem_γ : jB.comp ι ∈ LinearMap.range (RepHom.postComp (U := K) W.α) := by
    rw [W.hse.range_postComp_hom_eq_ker K]; exact hHomKUr.elim _ _
  rcases hmem_γ with ⟨γ, hγ⟩
  have hγ_mono : γ.IsMono :=
    isMono_of_comp (hγ.symm ▸ RepHom.isMono_comp hjB_mono hse_Kf.mono)
  have hK_proj : ∀ V : SpeciesRep hB₀, InSubcat Q V → Subsingleton (RepExt1 K V) :=
    fun V hVQ ↦ ShortExact.ext1_subsingleton_of_mono γ hγ_mono V
      (ext1_relProjRep_subsingleton hB₀ hacyc Q W.v V hVQ)
  have hK_relProj : InAdd (relProjSum hB₀ hacyc Q) K :=
    relProj_inAdd_relProjSum hB₀ hacyc Q K hKQ hK_proj
  rcases exists_indec_decomp K with ⟨m, F, hF, ⟨eF⟩⟩
  have hm0 : m ≠ 0 := by
    intro hm; subst hm; apply hK_ne; rw [eF.totalDim_eq, totalDim_piRep]; simp
  let t0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm0⟩
  have hF_sub : ∀ t : Fin m, InAdd K (F t) := fun t ↦ by
    cases m with
    | zero => exact Fin.elim0 t
    | succ m' =>
      have es : RepIso (prodRep (piRep fun u : Fin m' ↦ F (t.succAbove u)) (F t)) K :=
        (RepIso.prodComm _ _).trans ((RepIso.piSplitAt F t).symm.trans eF.symm)
      exact inAdd_directSummand es (inAdd_self K)
  have hF_proj : ∀ t : Fin m, ∃ v : {v : Fin n // v ∉ Q},
      Nonempty (RepIso (F t) (relProjRep hB₀ hacyc Q v.1)) := fun t ↦
    (inAdd_piRep_indec_iff
      (fun v : {v : Fin n // v ∉ Q} ↦ isIndec_relProjRep hB₀ hacyc Q v.2) (hF t)).mp
      (inAdd_trans hK_relProj (hF_sub t))
  choose vt hvt using hF_proj
  have hU_vanish : ∀ t : Fin m, Subsingleton (U.space (vt t).1) := fun t ↦ by
    have hHomFtU : Subsingleton (RepHom (F t) U) := inAdd_hom_left hHomKU (hF_sub t)
    have hHomPU : Subsingleton (RepHom (relProjRep hB₀ hacyc Q (vt t).1) U) :=
      ((Classical.choice (hvt t)).homEquivLeft U).toEquiv.subsingleton_congr.mpr hHomFtU
    exact (homRelProjEquiv hB₀ hacyc Q (vt t).1 U
      (T.restRep_inSubcat k)).toEquiv.subsingleton_congr.mp hHomPU
  let v₀ : Fin n := (vt t0).1
  have hv₀ : v₀ ∉ Q := (vt t0).2
  have hU0 : Subsingleton (U.space v₀) := hU_vanish t0
  have hvt_eq : ∀ t : Fin m, vt t = vt t0 := fun t ↦
    Subtype.ext (T.rigid_shift_unique k (vt t).2 hv₀ (hU_vanish t) hU0)
  let P₀ := relProjRep hB₀ hacyc Q v₀
  let et : ∀ t : Fin m, RepIso (F t) P₀ := fun t ↦
    (Classical.choice (hvt t)).trans (by rw [hvt_eq t]; exact RepIso.refl P₀)
  let eK : RepIso (powRep P₀ m) K :=
    { toHom := eF.invHom.comp
        (piMk fun t ↦ (et t).invHom.comp (piProj (fun _ : Fin m ↦ P₀) t))
      invHom := (piMk fun t ↦ (et t).toHom.comp (piProj F t)).comp eF.toHom
      inv_comp := by
        calc
          ((piMk fun t ↦ (et t).toHom.comp (piProj F t)).comp eF.toHom).comp
              (eF.invHom.comp (piMk fun t ↦ (et t).invHom.comp (piProj (fun _ ↦ P₀) t)))
            = (piMk fun t ↦ (et t).toHom.comp (piProj F t)).comp
                ((eF.toHom.comp eF.invHom).comp
                  (piMk fun t ↦ (et t).invHom.comp (piProj (fun _ ↦ P₀) t))) := by
              simp only [RepHom.comp_assoc]
          _ = (piMk fun t ↦ (et t).toHom.comp (piProj F t)).comp
                (piMk fun t ↦ (et t).invHom.comp (piProj (fun _ ↦ P₀) t)) := by
              rw [eF.comp_inv, RepHom.id_comp]
          _ = RepHom.id (powRep P₀ m) := by
              ext i x; funext t
              change ((et t).toHom.comp (et t).invHom).apply i (x t) = x t
              rw [(et t).comp_inv]; rfl
      comp_inv := by
        calc
          (eF.invHom.comp (piMk fun t ↦ (et t).invHom.comp (piProj (fun _ ↦ P₀) t))).comp
              ((piMk fun t ↦ (et t).toHom.comp (piProj F t)).comp eF.toHom)
            = eF.invHom.comp (((piMk fun t ↦ (et t).invHom.comp (piProj (fun _ ↦ P₀) t)).comp
                (piMk fun t ↦ (et t).toHom.comp (piProj F t))).comp eF.toHom) := by
              simp only [RepHom.comp_assoc]
          _ = eF.invHom.comp ((RepHom.id (piRep F)).comp eF.toHom) := by
              congr 2; ext i x; funext t
              change ((et t).invHom.comp (et t).toHom).apply i (x t) = x t
              rw [(et t).inv_comp]; rfl
          _ = RepHom.id K := by rw [RepHom.id_comp, eF.inv_comp] }
  have hpre_f_zero : ∀ h : RepHom U' X_B, h.comp f = 0 := fun h ↦ by
    by_contra hne0
    have hiso := hXB.end_isIso_of_ne_zero hXBXB hne0
    have hf_mono : f.IsMono := isMono_of_comp hiso.1
    exact hXB_not (inAdd_of_iso (RepIso.ofBijective f hf_mono hepi).symm M.approx.1)
  have hpre_ι_bij : Function.Bijective (RepHom.preComp (W := X_B) ι) := by
    refine ⟨?_, fun ψ ↦ ?_⟩
    · rw [← LinearMap.ker_eq_bot, ← hse_Kf.range_preComp_hom_eq_ker X_B, Submodule.eq_bot_iff]
      rintro _ ⟨h, rfl⟩; exact hpre_f_zero h
    · have hU'XB : Subsingleton (RepExt1 U' X_B) := inAdd_ext1_left hUXB M.approx.1
      have hmem : ψ ∈ LinearMap.range (RepHom.preComp (W := X_B) ι) := by
        rw [hse_Kf.range_preComp_hom_eq_ker_connContra X_B]; exact hU'XB.elim _ _
      exact hmem
  have hm1 : m = 1 := by
    by_contra hne1; have hm2 : 2 ≤ m := by omega
    let s0 : Fin m := ⟨0, by omega⟩
    let s1 : Fin m := ⟨1, by omega⟩
    have hs01 : s1 ≠ s0 := fun h ↦ Nat.one_ne_zero (congr_arg Fin.val h)
    let proj0 : RepHom (powRep P₀ m) (powRep P₀ m) :=
      (piIncl (fun _ : Fin m ↦ P₀) s0).comp (piProj (fun _ : Fin m ↦ P₀) s0)
    let ψ : RepHom K X_B := (ι.comp eK.toHom).comp (proj0.comp eK.invHom)
    rcases hpre_ι_bij.2 ψ with ⟨φ, hφ⟩
    have hP0_ne : P₀.totalDim ≠ 0 := (isIndec_relProjRep hB₀ hacyc Q hv₀).1
    have hex_nz : ∃ (i : Fin n) (x : P₀.space i), x ≠ 0 := by
      by_contra hall; push Not at hall
      exact hP0_ne ((totalDim_eq_zero_iff P₀).mpr fun i ↦
        ⟨fun a b ↦ (hall i a).trans (hall i b).symm⟩)
    rcases hex_nz with ⟨i, x, hx⟩
    let y0 : K.space i := eK.toHom.apply i (Pi.single (M := fun _ : Fin m ↦ P₀.space i) s0 x)
    let y1 : K.space i := eK.toHom.apply i (Pi.single (M := fun _ : Fin m ↦ P₀.space i) s1 x)
    have hφy0 : φ.apply i (ι.apply i y0) = ι.apply i y0 := by
      have h1 := congr_arg (fun g : RepHom K X_B ↦ g.apply i y0) hφ
      change φ.apply i (ι.apply i y0) = ψ.apply i y0 at h1; rw [h1]
      have heinv : eK.invHom.apply i y0 = Pi.single (M := fun _ : Fin m ↦ P₀.space i) s0 x := by
        change (eK.invHom.comp eK.toHom).apply i _ = _; rw [eK.inv_comp]; rfl
      have hproj0 : proj0.apply i (eK.invHom.apply i y0) =
          Pi.single (M := fun _ : Fin m ↦ P₀.space i) s0 x := by
        rw [heinv]; funext t
        change Pi.single (M := fun _ : Fin m ↦ P₀.space i) s0
          (Pi.single (M := fun _ : Fin m ↦ P₀.space i) s0 x s0) t = _
        rw [Pi.single_eq_same]
      change ι.apply i (eK.toHom.apply i (proj0.apply i (eK.invHom.apply i y0))) = _; rw [hproj0]
    have hιy0_ne : ι.apply i y0 ≠ 0 := by
      intro h0
      have hy0_0 : y0 = 0 := hse_Kf.mono i (h0.trans (map_zero _).symm)
      have hp0 : Pi.single (M := fun _ : Fin m ↦ P₀.space i) s0 x = 0 :=
        (eK.toLinearEquiv i).injective (hy0_0.trans (map_zero _).symm)
      exact hx (by simpa using congr_fun hp0 s0)
    have hφ_ne : φ ≠ 0 := fun h0 ↦ hιy0_ne (by rw [← hφy0, h0]; rfl)
    have hφ_mono : φ.IsMono := (hXB.end_isIso_of_ne_zero hXBXB hφ_ne).1
    have hφy1 : φ.apply i (ι.apply i y1) = 0 := by
      have h1 := congr_arg (fun g : RepHom K X_B ↦ g.apply i y1) hφ
      change φ.apply i (ι.apply i y1) = ψ.apply i y1 at h1; rw [h1]
      have heinv : eK.invHom.apply i y1 = Pi.single (M := fun _ : Fin m ↦ P₀.space i) s1 x := by
        change (eK.invHom.comp eK.toHom).apply i _ = _; rw [eK.inv_comp]; rfl
      have hproj1 : proj0.apply i (eK.invHom.apply i y1) = 0 := by
        rw [heinv]; funext t
        change Pi.single (M := fun _ : Fin m ↦ P₀.space i) s0
          (Pi.single (M := fun _ : Fin m ↦ P₀.space i) s1 x s0) t = 0
        rw [Pi.single_eq_of_ne (Ne.symm hs01)]; simp
      change ι.apply i (eK.toHom.apply i (proj0.apply i (eK.invHom.apply i y1))) = 0
      rw [hproj1, map_zero, map_zero]
    have hιy1_0 : ι.apply i y1 = 0 := hφ_mono i (hφy1.trans (map_zero _).symm)
    have hy1_0 : y1 = 0 := hse_Kf.mono i (hιy1_0.trans (map_zero _).symm)
    have hp1 : Pi.single (M := fun _ : Fin m ↦ P₀.space i) s1 x = 0 :=
      (eK.toLinearEquiv i).injective (hy1_0.trans (map_zero _).symm)
    exact hx (by simpa using congr_fun hp1 s1)
  have eP0K : RepIso P₀ K := by subst hm1; exact (RepIso.piFinOne P₀).symm.trans eK
  let ι' : RepHom P₀ X_B := ι.comp eP0K.toHom
  have hse' : ShortExact ι' f :=
    { mono := RepHom.isMono_comp hse_Kf.mono (fun i ↦ (eP0K.toLinearEquiv i).injective), epi := hepi
      exact := fun i ↦ by
        rw [← hse_Kf.exact i]; ext x; simp only [LinearMap.mem_range]; constructor
        · rintro ⟨a, rfl⟩; exact ⟨eP0K.toHom.apply i a, rfl⟩
        · rintro ⟨b, rfl⟩
          exact ⟨eP0K.invHom.apply i b, by
            have h1 : eP0K.toHom.apply i (eP0K.invHom.apply i b) = b :=
              congr_arg (fun g : RepHom K K ↦ g.apply i b) eP0K.comp_inv
            change ι.apply i (eP0K.toHom.apply i (eP0K.invHom.apply i b)) = ι.apply i b
            rw [h1]⟩ }
  have hU'v0 : Subsingleton (U'.space v₀) :=
    inAdd_inSubcat (Q := {v₀}) (fun q hq ↦ by simpa [Finset.mem_singleton.mp hq] using hU0)
      M.approx.1 v₀ (Finset.mem_singleton_self v₀)
  have hHomP0U' : Subsingleton (RepHom P₀ U') :=
    (homRelProjEquiv hB₀ hacyc Q v₀ U'
      (inAdd_inSubcat (T.restRep_inSubcat k) M.approx.1)).toEquiv.subsingleton_congr.mpr hU'v0
  have hpost_bij : Function.Bijective (RepHom.postComp (U := P₀) ι') := by
    refine ⟨hse'.postComp_hom_injective P₀, fun g ↦ ?_⟩
    have hmem : g ∈ LinearMap.range (RepHom.postComp (U := P₀) ι') := by
      rw [hse'.range_postComp_hom_eq_ker P₀]; exact hHomP0U'.elim _ _
    exact hmem
  have hend : Module.finrank (ZMod 2) (RepHom X_B X_B) = (d v₀).toNat := by
    rw [(LinearEquiv.ofBijective _ hpre_ι_bij).finrank_eq,
      (eP0K.homEquivLeft X_B).finrank_eq,
      ← (LinearEquiv.ofBijective _ hpost_bij).finrank_eq,
      finrank_end_relProjRep hB₀ hacyc Q hv₀]
  have hno_comp : ∀ Y : SpeciesRep hB₀, IsIndec Y → InSubcat Q Y → ¬ InAdd U Y →
      Subsingleton (RepExt1 U Y) → Subsingleton (RepExt1 Y U) →
      Subsingleton (RepExt1 Y Y) → IsEmpty (RepIso Y X_B) → False :=
    fun Y hY hYQ hYnot hUY hYU hYY hne ↦ by
      rcases exists_univExt_inAdd_of_nonIso_bongartz hB₀ hacyc T k
          hY hYQ hYnot hUY hYU hYY hne
        with ⟨s, Z, ιZ, _, hseZ, hs0, hZ_add, _⟩
      let s0 : Fin s := ⟨0, Nat.pos_of_ne_zero hs0⟩
      have hι0_mono : (ιZ.comp (piIncl (fun _ : Fin s ↦ X_B) s0)).IsMono :=
        RepHom.isMono_comp hseZ.mono (piIncl_isMono (fun _ : Fin s ↦ X_B) s0)
      have hZv0 : Subsingleton (Z.space v₀) :=
        inAdd_inSubcat (Q := {v₀}) (fun q hq ↦ by simpa [Finset.mem_singleton.mp hq] using hU0)
          hZ_add v₀ (Finset.mem_singleton_self v₀)
      have hXBv0 : Subsingleton (X_B.space v₀) :=
        inSubcat_of_mono hι0_mono (Q := {v₀})
          (fun q hq ↦ by simpa [Finset.mem_singleton.mp hq] using hZv0)
          v₀ (Finset.mem_singleton_self v₀)
      exact T.complement_nontrivial_at_vanishing k hv₀ hU0 hXB hXB_Q hXB_not
        hUXB hXBU hXBXB hXBv0
  exact ⟨{
    v₀ := v₀, hv₀ := hv₀, hU0 := hU0, U' := U', ι := ι', f := f,
    hU'_add := M.approx.1, hse := hse', hend := hend, hno_comp := hno_comp }⟩

/-- Every `(T, k)` falls into either Case A (representation complement) or Case B (shifted
projective complement). -/
def exchangeCase (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (k : Fin n) :
    CaseAWitness hB₀ hacyc T k ⊕ CaseBWitness hB₀ hacyc T k := by
  classical
  let M := Classical.choice (exists_minLeftApprox (T.restRep k) (bongartzComp hB₀ hacyc T k))
  exact if h : M.hom.IsEpi then
    Sum.inr (Classical.choice (exists_caseB_of_epi hB₀ hacyc T k M h))
  else
    Sum.inl (Classical.choice (exists_caseA_of_not_epi hB₀ hacyc T k M h))

end ExchangeCases

/-! ### 4. Support Tilting Mutation and `g`-Vector Update -/

/-- Unconditional endomorphism dimension of the Bongartz complement:
`dim End(bongartzComp T k) = (d k).toNat`. -/
theorem bongartzComp_end_dim (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (k : Fin n) :
    Module.finrank (ZMod 2)
      (RepHom (bongartzComp hB₀ hacyc T k) (bongartzComp hB₀ hacyc T k)) = (d k).toNat := by
  have hdim_k := T.end_dim k
  cases hTk : T.item k with
  | inl X =>
    simp only [hTk] at hdim_k
    by_cases hG : Nonempty (RepIso X (bongartzComp hB₀ hacyc T k))
    · rcases hG with ⟨e⟩
      rw [← hdim_k]
      exact ((e.homEquivLeft (bongartzComp hB₀ hacyc T k)).trans
        (e.homEquivRight X).symm).finrank_eq
    · have hne : IsEmpty (RepIso X (bongartzComp hB₀ hacyc T k)) := ⟨fun e ↦ hG ⟨e⟩⟩
      cases hC : exchangeCase hB₀ hacyc T k with
      | inl wA =>
        rcases wA.huniq X (T.indec k X hTk) (T.item_inl_inSubcat k hTk)
            (T.item_inl_not_inAdd_restRep k hTk) (T.restRep_ext1_item_inl k hTk)
            (T.item_inl_ext1_restRep k hTk) (T.rigid k k X X hTk hTk) hne with ⟨e⟩
        rw [← wA.hend, ← hdim_k]
        exact ((e.homEquivLeft wA.XR).trans (e.homEquivRight X).symm).finrank_eq
      | inr wB =>
        exact (wB.hno_comp X (T.indec k X hTk) (T.item_inl_inSubcat k hTk)
          (T.item_inl_not_inAdd_restRep k hTk) (T.restRep_ext1_item_inl k hTk)
          (T.item_inl_ext1_restRep k hTk) (T.rigid k k X X hTk hTk) hne).elim
  | inr v =>
    simp only [hTk] at hdim_k
    have hv : v ∉ T.restQ k := fun hmem ↦ by
      rcases (T.mem_restQ_iff k v).mp hmem with ⟨j, hjk, hj⟩
      exact T.pair_shift j k v v hjk hj hTk rfl
    have hUv : Subsingleton ((T.restRep k).space v) :=
      @Pi.instSubsingleton _ _ fun a ↦
        T.vanish a.1 k _ v (T.item_eq_inl_restRepFamily k a) hTk
    cases hC : exchangeCase hB₀ hacyc T k with
    | inl wA => exact (wA.hno_vanish v hv hUv).elim
    | inr wB =>
      have hv_eq : wB.v₀ = v := T.rigid_shift_unique k wB.hv₀ hv wB.hU0 hUv
      rw [wB.hend, hv_eq, hdim_k]

/-- If `T.item k = Sum.inl X_R` is red (`¬ isGreen`), then `X_R` sits in a Case A exchange
short exact sequence `0 → X_B → U' → X_R → 0` with `U' ∈ add(U_k)`. -/
theorem exists_exchange_seq_inl (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (k : Fin n) {X_R : SpeciesRep hB₀}
    (hTk : T.item k = Sum.inl X_R) (hred : ¬ T.isGreen hB₀ hacyc k) :
    ∃ (U' : SpeciesRep hB₀) (f : RepHom (bongartzComp hB₀ hacyc T k) U')
      (q : RepHom U' X_R), InAdd (T.restRep k) U' ∧ ShortExact f q := by
  have hne : IsEmpty (RepIso X_R (bongartzComp hB₀ hacyc T k)) :=
    ⟨fun e ↦ hred ((isGreen_of_item_inl_iff hTk).mpr ⟨e⟩)⟩
  cases hC : exchangeCase hB₀ hacyc T k with
  | inl wA =>
    rcases wA.huniq X_R (T.indec k X_R hTk) (T.item_inl_inSubcat k hTk)
        (T.item_inl_not_inAdd_restRep k hTk) (T.restRep_ext1_item_inl k hTk)
        (T.item_inl_ext1_restRep k hTk) (T.rigid k k X_R X_R hTk hTk) hne with ⟨e⟩
    refine ⟨wA.U', wA.f, e.invHom.comp wA.q, wA.hU'_add,
      { mono := wA.hse.mono
        epi := RepHom.isEpi_comp (fun i ↦ (e.toLinearEquiv i).symm.surjective) wA.hse.epi
        exact := fun i ↦ by
          rw [wA.hse.exact i]; ext x; simp only [LinearMap.mem_ker, RepHom.comp_apply]
          exact ⟨fun h ↦ by rw [h, map_zero],
            fun h ↦ (e.toLinearEquiv i).symm.injective (h.trans (map_zero _).symm)⟩ }⟩
  | inr wB =>
    exact (wB.hno_comp X_R (T.indec k X_R hTk) (T.item_inl_inSubcat k hTk)
      (T.item_inl_not_inAdd_restRep k hTk) (T.restRep_ext1_item_inl k hTk)
      (T.item_inl_ext1_restRep k hTk) (T.rigid k k X_R X_R hTk hTk) hne).elim

/-- If `T.item k = Sum.inr v₀`, then `relProjRep Q_k v₀` sits in a Case B exchange
short exact sequence `0 → relProjRep Q_k v₀ → X_B → U' → 0` with `U' ∈ add(U_k)`. -/
theorem exists_exchange_seq_inr (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (k : Fin n) {v₀ : Fin n} (hTk : T.item k = Sum.inr v₀) :
    ∃ (U' : SpeciesRep hB₀)
      (ι : RepHom (relProjRep hB₀ hacyc (T.restQ k) v₀) (bongartzComp hB₀ hacyc T k))
      (f : RepHom (bongartzComp hB₀ hacyc T k) U'),
      InAdd (T.restRep k) U' ∧ ShortExact ι f := by
  have hv : v₀ ∉ T.restQ k := fun hmem ↦ by
    rcases (T.mem_restQ_iff k v₀).mp hmem with ⟨j, hjk, hj⟩
    exact T.pair_shift j k v₀ v₀ hjk hj hTk rfl
  have hUv : Subsingleton ((T.restRep k).space v₀) :=
    @Pi.instSubsingleton _ _ fun a ↦
      T.vanish a.1 k _ v₀ (T.item_eq_inl_restRepFamily k a) hTk
  cases hC : exchangeCase hB₀ hacyc T k with
  | inl wA => exact (wA.hno_vanish v₀ hv hUv).elim
  | inr wB =>
    have hv_eq : wB.v₀ = v₀ := T.rigid_shift_unique k wB.hv₀ hv wB.hU0 hUv
    subst hv_eq; exact ⟨wB.U', wB.ι, wB.f, wB.hU'_add, wB.hse⟩

/-- Mutation of a support tilting tuple `T` at index `k`. -/
def mutate (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (k : Fin n) : SupportTilt hB₀ := by
  classical
  let newItem : SpeciesRep hB₀ ⊕ Fin n :=
    if T.isGreen hB₀ hacyc k then
      match exchangeCase hB₀ hacyc T k with
      | Sum.inl wA => Sum.inl wA.XR
      | Sum.inr wB => Sum.inr wB.v₀
    else
      Sum.inl (bongartzComp hB₀ hacyc T k)
  have hExt_Ua : ∀ (a : T.restRepIdx k) (W : SpeciesRep hB₀),
      Subsingleton (RepExt1 (T.restRep k) W) →
      Subsingleton (RepExt1 (T.restRepFamily k a) W) := fun a W hW ↦
    inAdd_ext1_left hW ((T.inAdd_restRep_indec_iff k (T.restRepFamily_indec k a)).mpr
      ⟨a, ⟨RepIso.refl _⟩⟩)
  have hExt_aU : ∀ (a : T.restRepIdx k) (W : SpeciesRep hB₀),
      Subsingleton (RepExt1 W (T.restRep k)) →
      Subsingleton (RepExt1 W (T.restRepFamily k a)) := fun a W hW ↦
    inAdd_ext1_right hW ((T.inAdd_restRep_indec_iff k (T.restRepFamily_indec k a)).mpr
      ⟨a, ⟨RepIso.refl _⟩⟩)
  have hnew_inl : ∀ X, newItem = Sum.inl X →
      IsIndec X ∧ ¬ InAdd (T.restRep k) X ∧ InSubcat (T.restQ k) X ∧
      Subsingleton (RepExt1 (T.restRep k) X) ∧ Subsingleton (RepExt1 X (T.restRep k)) ∧
      Subsingleton (RepExt1 X X) ∧ Module.finrank (ZMod 2) (RepHom X X) = (d k).toNat := by
    intro X hX; dsimp only [newItem] at hX; split_ifs at hX with hG
    · cases hC : exchangeCase hB₀ hacyc T k with
      | inl wA =>
        rw [hC] at hX; cases hX
        exact ⟨wA.hindec, wA.hnotAdd, wA.hQ, wA.hU_XR, wA.hXR_U, wA.hXR_XR,
          wA.hend.trans (T.bongartzComp_end_dim hB₀ hacyc k)⟩
      | inr wB => rw [hC] at hX; cases hX
    · cases hX
      exact ⟨bongartzComp_indec hB₀ hacyc T k, bongartzComp_not_inAdd hB₀ hacyc T k,
        bongartzComp_inSubcat hB₀ hacyc T k, restRep_ext1_bongartzComp hB₀ hacyc T k,
        bongartzComp_ext1_restRep hB₀ hacyc T k, bongartzComp_ext1_self hB₀ hacyc T k,
        T.bongartzComp_end_dim hB₀ hacyc k⟩
  have hnew_inr : ∀ v, newItem = Sum.inr v →
      v ∉ T.restQ k ∧ Subsingleton ((T.restRep k).space v) ∧ (d v).toNat = (d k).toNat := by
    intro v hv; dsimp only [newItem] at hv; split_ifs at hv with hG
    cases hC : exchangeCase hB₀ hacyc T k with
    | inl wA => rw [hC] at hv; cases hv
    | inr wB =>
      rw [hC] at hv; cases hv
      exact ⟨wB.hv₀, wB.hU0, wB.hend.symm.trans (T.bongartzComp_end_dim hB₀ hacyc k)⟩
  refine
    { item := fun j ↦ if j = k then newItem else T.item j
      indec := fun i X hX ↦ by
        by_cases hik : i = k
        · subst hik; simp only [↓reduceIte] at hX; exact (hnew_inl X hX).1
        · simp only [hik, ↓reduceIte] at hX; exact T.indec i X hX
      pair_rep := fun i j X Y hij hX hY ↦ by
        by_cases hik : i = k
        · subst hik
          have hjk : j ≠ i := Ne.symm hij
          simp only [↓reduceIte, hjk] at hX hY
          have hj_mem : j ∈ T.restRepIdx i :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk, by simp [hY]⟩
          have hj_eq : T.restRepFamily i ⟨j, hj_mem⟩ = Y :=
            Sum.inl.inj ((T.item_eq_inl_restRepFamily i ⟨j, hj_mem⟩).symm.trans hY)
          exact ⟨fun e ↦ (hnew_inl X hX).2.1 ((T.inAdd_restRep_indec_iff i
            (hnew_inl X hX).1).mpr ⟨⟨j, hj_mem⟩, ⟨hj_eq ▸ e⟩⟩)⟩
        · by_cases hjk : j = k
          · subst hjk
            simp only [hik, ↓reduceIte] at hX hY
            have hi_mem : i ∈ T.restRepIdx j :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik, by simp [hX]⟩
            have hi_eq : T.restRepFamily j ⟨i, hi_mem⟩ = X :=
              Sum.inl.inj ((T.item_eq_inl_restRepFamily j ⟨i, hi_mem⟩).symm.trans hX)
            exact ⟨fun e ↦ (hnew_inl Y hY).2.1 ((T.inAdd_restRep_indec_iff j
              (hnew_inl Y hY).1).mpr ⟨⟨i, hi_mem⟩, ⟨hi_eq ▸ e.symm⟩⟩)⟩
          · simp only [hik, hjk, ↓reduceIte] at hX hY
            exact T.pair_rep i j X Y hij hX hY
      pair_shift := fun i j u v hij hu hv ↦ by
        by_cases hik : i = k
        · subst hik
          have hjk : j ≠ i := Ne.symm hij
          simp only [↓reduceIte, hjk] at hu hv
          intro huv; subst huv
          exact (hnew_inr u hu).1 ((T.mem_restQ_iff i u).mpr ⟨j, hjk, hv⟩)
        · by_cases hjk : j = k
          · subst hjk
            simp only [hik, ↓reduceIte] at hu hv
            intro huv; subst huv
            exact (hnew_inr u hv).1 ((T.mem_restQ_iff j u).mpr ⟨i, hik, hu⟩)
          · simp only [hik, hjk, ↓reduceIte] at hu hv
            exact T.pair_shift i j u v hij hu hv
      rigid := fun i j X Y hX hY ↦ by
        by_cases hik : i = k
        · subst hik
          by_cases hjk : j = i
          · subst hjk; simp only [↓reduceIte] at hX hY
            have heq : X = Y := Sum.inl.inj (hX.symm.trans hY)
            subst heq; exact (hnew_inl X hX).2.2.2.2.2.1
          · simp only [↓reduceIte, hjk] at hX hY
            have hj_mem : j ∈ T.restRepIdx i :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk, by simp [hY]⟩
            have hj_eq : T.restRepFamily i ⟨j, hj_mem⟩ = Y :=
              Sum.inl.inj ((T.item_eq_inl_restRepFamily i ⟨j, hj_mem⟩).symm.trans hY)
            exact hj_eq ▸ hExt_aU ⟨j, hj_mem⟩ X (hnew_inl X hX).2.2.2.2.1
        · by_cases hjk : j = k
          · subst hjk; simp only [hik, ↓reduceIte] at hX hY
            have hi_mem : i ∈ T.restRepIdx j :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik, by simp [hX]⟩
            have hi_eq : T.restRepFamily j ⟨i, hi_mem⟩ = X :=
              Sum.inl.inj ((T.item_eq_inl_restRepFamily j ⟨i, hi_mem⟩).symm.trans hX)
            exact hi_eq ▸ hExt_Ua ⟨i, hi_mem⟩ Y (hnew_inl Y hY).2.2.2.1
          · simp only [hik, hjk, ↓reduceIte] at hX hY; exact T.rigid i j X Y hX hY
      vanish := fun i j X q hX hq ↦ by
        by_cases hik : i = k
        · subst hik
          by_cases hjk : j = i
          · subst hjk; simp only [↓reduceIte] at hX hq; rw [hX] at hq; cases hq
          · simp only [↓reduceIte, hjk] at hX hq
            exact (hnew_inl X hX).2.2.1 q ((T.mem_restQ_iff i q).mpr ⟨j, hjk, hq⟩)
        · by_cases hjk : j = k
          · subst hjk; simp only [hik, ↓reduceIte] at hX hq
            have hi_mem : i ∈ T.restRepIdx j :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hik, by simp [hX]⟩
            have hi_eq : T.restRepFamily j ⟨i, hi_mem⟩ = X :=
              Sum.inl.inj ((T.item_eq_inl_restRepFamily j ⟨i, hi_mem⟩).symm.trans hX)
            have hUq := (hnew_inr q hq).2.1
            rw [← hi_eq]
            exact ⟨fun x y ↦ by
              have h := congr_fun (hUq.elim (Pi.single ⟨i, hi_mem⟩ x)
                (Pi.single ⟨i, hi_mem⟩ y)) ⟨i, hi_mem⟩
              simpa using h⟩
          · simp only [hik, hjk, ↓reduceIte] at hX hq; exact T.vanish i j X q hX hq
      end_dim := fun i ↦ by
        by_cases hik : i = k
        · subst hik; simp only [↓reduceIte]
          cases hnew : newItem with
          | inl X => exact (hnew_inl X hnew).2.2.2.2.2.2
          | inr v => exact (hnew_inr v hnew).2.2
        · simp only [hik, ↓reduceIte]; exact T.end_dim i }

/-- Mutation at `k` leaves every entry `j ≠ k` unchanged. -/
@[simp]
theorem mutate_item_ne (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) {k j : Fin n} (hjk : j ≠ k) :
    (T.mutate hB₀ hacyc k).item j = T.item j := by simp [mutate, hjk]

/-- Mutation at `k` leaves the `g`-vector at every index `j ≠ k` unchanged. -/
@[simp]
theorem mutate_gVec_ne (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) {k j : Fin n} (hjk : j ≠ k) :
    (T.mutate hB₀ hacyc k).gVec j = T.gVec j := by
  rw [gVec_def, gVec_def, mutate_item_ne hB₀ hacyc T hjk]

/-- Mutation at `k` flips the green/red parity at index `k`. -/
theorem mutate_isGreen_self (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (k : Fin n) :
    (T.mutate hB₀ hacyc k).isGreen hB₀ hacyc k ↔ ¬ T.isGreen hB₀ hacyc k := by
  have hagree : ∀ j ≠ k, (T.mutate hB₀ hacyc k).item j = T.item j :=
    fun j hjk ↦ T.mutate_item_ne hB₀ hacyc hjk
  rcases bongartzComp_iso_of_agree_ne hB₀ hacyc hagree with ⟨eB⟩
  by_cases hG : T.isGreen hB₀ hacyc k
  · refine ⟨fun hG' _ ↦ ?_, fun hnot ↦ (hnot hG).elim⟩
    rw [isGreen_iff] at hG'
    have hitem : (T.mutate hB₀ hacyc k).item k =
        match exchangeCase hB₀ hacyc T k with
        | Sum.inl wA => Sum.inl wA.XR
        | Sum.inr wB => Sum.inr wB.v₀ := by simp [mutate, hG]
    rw [hitem] at hG'
    cases hC : exchangeCase hB₀ hacyc T k with
    | inl wA => rw [hC] at hG'; rcases hG' with ⟨e⟩; exact wA.hneXB.false (e.trans eB)
    | inr wB => rw [hC] at hG'; exact hG'
  · refine ⟨fun _ ↦ hG, fun _ ↦ ?_⟩
    rw [isGreen_iff]
    have hitem : (T.mutate hB₀ hacyc k).item k = Sum.inl (bongartzComp hB₀ hacyc T k) := by
      simp [mutate, hG]
    rw [hitem]; exact ⟨eB.symm⟩

/-- Unified `g`-vector update formula for mutation at `k` (holding in both Case A and Case B,
for both green-to-red and red-to-green mutations). -/
theorem mutate_gVec_self (hB₀ : B₀.IsSkewSymmetrizer d) (hacyc : IsAcyclicDiagram B₀)
    (T : SupportTilt hB₀) (k : Fin n) :
    ∃ m : Fin n → ℕ, m k = 0 ∧
      (T.mutate hB₀ hacyc k).gVec k = -T.gVec k + ∑ j : Fin n, (m j : ℤ) • T.gVec j := by
  classical
  have hInAdd_gVec : ∀ (U' : SpeciesRep hB₀), InAdd (T.restRep k) U' →
      ∃ c : Fin n → ℕ, c k = 0 ∧
        dimVecToGVec B₀ U'.dimVec = ∑ j : Fin n, (c j : ℤ) • T.gVec j := by
    intro U' hU'
    rcases inAdd_piRep_dimVec_sum_nat (T.restRepFamily_indec k) hU' with ⟨c0, hc0⟩
    let c : Fin n → ℕ := fun j ↦ if h : j ∈ T.restRepIdx k then c0 ⟨j, h⟩ else 0
    refine ⟨c, by simp [c], ?_⟩
    rw [hc0, dimVecToGVec_sum]
    have hrew : ∀ a : T.restRepIdx k,
        dimVecToGVec B₀ ((c0 a : ℤ) • (T.restRepFamily k a).dimVec) =
          (c0 a : ℤ) • T.gVec a.1 := fun a ↦ by
      rw [dimVecToGVec_smul]; congr 1
      exact (gVec_of_item_inl (T.item_eq_inl_restRepFamily k a)).symm
    simp_rw [hrew]
    rw [← Finset.sum_subset (Finset.subset_univ (T.restRepIdx k)) (fun j _ hj ↦ by
      simp only [c, dite_eq_right (fun h ↦ (hj h).elim), Nat.cast_zero, zero_smul])]
    rw [← Finset.sum_coe_sort (T.restRepIdx k)]
    refine Finset.sum_congr rfl fun a _ ↦ by
      dsimp only [c]; split_ifs with h
      · rfl
      · exact (h a.2).elim
  have hTrace_gVec : ∀ (v₀ : Fin n),
      ∃ r : Fin n → ℕ, r k = 0 ∧
        -dimVecToGVec B₀ (relProjTrace hB₀ hacyc (T.restQ k) v₀).toRep.dimVec =
          ∑ j : Fin n, (r j : ℤ) • T.gVec j := by
    intro v₀
    have hTr_add : InAdd (projOfFinset hB₀ hacyc (T.restQ k))
        (relProjTrace hB₀ hacyc (T.restQ k) v₀).toRep :=
      relProjTrace_is_directSummand hB₀ hacyc (T.restQ k) v₀
    rcases inAdd_piRep_dimVec_sum_nat
        (fun q : T.restQ k ↦ isIndec_projRep hB₀ hacyc q.1) hTr_add with ⟨c0, hc0⟩
    let r : Fin n → ℕ := fun j ↦
      if j ≠ k then
        match T.item j with
        | Sum.inl _ => 0
        | Sum.inr q => if hq : q ∈ T.restQ k then c0 ⟨q, hq⟩ else 0
      else 0
    refine ⟨r, by simp [r], ?_⟩
    rw [hc0, dimVecToGVec_sum, ← Finset.sum_neg_distrib]
    have hterm : ∀ q : T.restQ k,
        -dimVecToGVec B₀ ((c0 q : ℤ) • (projRep hB₀ hacyc q.1).dimVec) =
          (c0 q : ℤ) • (-Pi.single q.1 (1 : ℤ)) := fun q ↦ by
      rw [dimVecToGVec_smul, dimVecToGVec_projRep, ← smul_neg]
    simp_rw [hterm]
    rw [← Finset.sum_subset (Finset.subset_univ (T.restShiftIdx k)) (fun j _ hj ↦ by
      by_cases hjk : j = k
      · simp [r, hjk]
      · have hL : ¬ (T.item j).isRight := fun hR ↦
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk, hR⟩)
        cases hitem : T.item j with
        | inl _ => simp [r, hjk, hitem]
        | inr _ => simp [hitem] at hL)]
    let φ : Fin n → Fin n := fun j ↦ match T.item j with | Sum.inl _ => j | Sum.inr q => q
    have hbij : ∀ q : T.restQ k, ∃! j ∈ T.restShiftIdx k, φ j = q.1 := fun q ↦ by
      rcases (T.mem_restQ_iff k q.1).mp q.2 with ⟨j, hjk, hj⟩
      refine ⟨j, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjk, by simp [hj]⟩,
        by simp [φ, hj]⟩, fun j' ⟨hj'mem, hj'φ⟩ ↦ ?_⟩
      have hj'R := (Finset.mem_filter.mp hj'mem).2.2
      cases hj' : T.item j' with
      | inl _ => simp [hj'] at hj'R
      | inr q' =>
        have hqq' : q' = q.1 := by simpa [φ, hj'] using hj'φ
        by_contra hne; exact T.pair_shift j' j q' q.1 hne hj' hj hqq'
    rw [← Finset.sum_coe_sort (T.restShiftIdx k)]
    refine Finset.sum_bij (fun q _ ↦ ⟨(hbij q).choose, (hbij q).choose_spec.1.1⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro q₁ _ q₂ _ heq
      have hj1 := (hbij q₁).choose_spec.1.2
      have hj2 := (hbij q₂).choose_spec.1.2
      have hch : (hbij q₁).choose = (hbij q₂).choose := congr_arg Subtype.val heq
      rw [hch] at hj1
      exact Subtype.ext (hj1.symm.trans hj2)
    · intro ⟨j, hj⟩ _
      have hjf := Finset.mem_filter.mp hj
      cases hitem : T.item j with
      | inl _ => simp [hitem] at hjf
      | inr q =>
        have hq : q ∈ T.restQ k := (T.mem_restQ_iff k q).mpr ⟨j, hjf.2.1, hitem⟩
        refine ⟨⟨q, hq⟩, Finset.mem_univ _, Subtype.ext ?_⟩
        exact ((hbij ⟨q, hq⟩).choose_spec.2 j ⟨hj, by simp [φ, hitem]⟩).symm
    · intro q _
      let j := (hbij q).choose
      have hjmem : j ∈ T.restShiftIdx k := (hbij q).choose_spec.1.1
      have hjφ : φ j = q.1 := (hbij q).choose_spec.1.2
      have hjf := Finset.mem_filter.mp hjmem
      cases hitem : T.item j with
      | inl _ => simp [hitem] at hjf
      | inr q' =>
        have hqq' : q' = q.1 := by simpa [φ, hitem] using hjφ
        subst hqq'
        have hrj : r j = c0 q := by simp [r, hjf.2.1, hitem, q.2]
        have hgj : T.gVec j = -Pi.single q.1 (1 : ℤ) := gVec_of_item_inr hitem
        change (c0 q : ℤ) • (-Pi.single q.1 (1 : ℤ)) = (r j : ℤ) • T.gVec j
        rw [hrj, hgj]
  by_cases hG : T.isGreen hB₀ hacyc k
  · have hTk_gVec : T.gVec k = dimVecToGVec B₀ (bongartzComp hB₀ hacyc T k).dimVec := by
      rw [isGreen_iff] at hG
      cases hTk : T.item k with
      | inl X =>
        rw [hTk] at hG; rcases hG with ⟨e⟩
        rw [gVec_of_item_inl hTk]; exact dimVecToGVec_of_iso e
      | inr _ => rw [hTk] at hG; exact hG.elim
    cases hC : exchangeCase hB₀ hacyc T k with
    | inl wA =>
      rcases hInAdd_gVec wA.U' wA.hU'_add with ⟨c, hck, hc⟩
      refine ⟨c, hck, ?_⟩
      have hmut : (T.mutate hB₀ hacyc k).gVec k = dimVecToGVec B₀ wA.XR.dimVec :=
        gVec_of_item_inl (by simp [mutate, hG, hC])
      have hdim := dimVecToGVec_shortExact wA.hse
      rw [hmut, hTk_gVec, ← hc]
      funext i; have hi := congr_fun hdim i
      simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith
    | inr wB =>
      rcases hInAdd_gVec wB.U' wB.hU'_add with ⟨c, hck, hc⟩
      rcases hTrace_gVec wB.v₀ with ⟨r, hrk, hr⟩
      refine ⟨fun j ↦ c j + r j, by simp [hck, hrk], ?_⟩
      have hmut : (T.mutate hB₀ hacyc k).gVec k = -Pi.single wB.v₀ (1 : ℤ) :=
        gVec_of_item_inr (by simp [mutate, hG, hC])
      have hdim1 := dimVecToGVec_shortExact wB.hse
      have hdim2 := dimVecToGVec_shortExact (ShortExact.ofSubrep
        (relProjTrace hB₀ hacyc (T.restQ k) wB.v₀))
      rw [dimVecToGVec_projRep] at hdim2; rw [hmut, hTk_gVec]
      funext i
      have hi1 := congr_fun hdim1 i; have hi2 := congr_fun hdim2 i
      have hci := congr_fun hc i; have hri := congr_fun hr i
      simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Nat.cast_add, add_mul, Finset.sum_add_distrib] at hi1 hi2 hci hri ⊢
      linarith
  · have hmut : (T.mutate hB₀ hacyc k).gVec k =
        dimVecToGVec B₀ (bongartzComp hB₀ hacyc T k).dimVec :=
      gVec_of_item_inl (by simp [mutate, hG])
    cases hTk : T.item k with
    | inl X_R =>
      rcases T.exists_exchange_seq_inl hB₀ hacyc k hTk hG with ⟨U', f, q, hU'_add, hse⟩
      rcases hInAdd_gVec U' hU'_add with ⟨c, hck, hc⟩
      refine ⟨c, hck, ?_⟩
      have hdim := dimVecToGVec_shortExact hse
      have hTg : T.gVec k = dimVecToGVec B₀ X_R.dimVec := gVec_of_item_inl hTk
      rw [hmut, hTg, ← hc]
      funext i; have hi := congr_fun hdim i
      simp only [Pi.add_apply, Pi.neg_apply] at hi ⊢; linarith
    | inr v₀ =>
      rcases T.exists_exchange_seq_inr hB₀ hacyc k hTk with ⟨U', ι, f, hU'_add, hse⟩
      rcases hInAdd_gVec U' hU'_add with ⟨c, hck, hc⟩
      rcases hTrace_gVec v₀ with ⟨r, hrk, hr⟩
      refine ⟨fun j ↦ c j + r j, by simp [hck, hrk], ?_⟩
      have hdim1 := dimVecToGVec_shortExact hse
      have hdim2 := dimVecToGVec_shortExact (ShortExact.ofSubrep
        (relProjTrace hB₀ hacyc (T.restQ k) v₀))
      rw [dimVecToGVec_projRep] at hdim2
      have hTg : T.gVec k = -Pi.single v₀ (1 : ℤ) := gVec_of_item_inr hTk
      rw [hmut, hTg]
      funext i
      have hi1 := congr_fun hdim1 i; have hi2 := congr_fun hdim2 i
      have hci := congr_fun hc i; have hri := congr_fun hr i
      simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Nat.cast_add, add_mul, Finset.sum_add_distrib] at hi1 hi2 hci hri ⊢
      linarith

end SupportTilt

end SpeciesRep

end TauCeti
