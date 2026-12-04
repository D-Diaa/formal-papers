module

public import PaperLib.KnotTheory.Khovanov.BurnsidePathSort

/-!
# Canonical Sorted Burnside Cube Spans and Cocycle Pentagon

This module builds canonical right-associated path-concatenation `2`-isomorphisms `pathAppendIso`,
canonical sorted cube spans `cubeSpan`, and functorial composition `2`-isomorphisms `cubeCompIso`
for Burnside cube functors `PaperLib.KhovanovHomotopy.BurnsideCubeFunctor` in
`PaperLib.KhovanovHomotopy.BurnsideTwoCat`, and proves the Mac Lane cocycle pentagon
`cubeCompIso_assoc` under `BurnsideCubeFunctor.IsThreeCubeCoherent`, working under standard Lean
axioms.

## Main definitions

- `PaperLib.KhovanovHomotopy.pathAppendIso`: canonical `2`-isomorphism identifying fiber-product
  composition of path spans with list concatenation.
- `PaperLib.KhovanovHomotopy.cubeSpan`: canonical sorted correspondence span along `S ⊆ T`.
- `PaperLib.KhovanovHomotopy.cubeCompIso`: canonical composition `2`-isomorphism
  `cubeSpan F hMT ≫ cubeSpan F hSM ≅ cubeSpan F (hSM.trans hMT)`.
- `PaperLib.KhovanovHomotopy.cubeSpanCovByIso`: canonical `2`-isomorphism comparing `cubeSpan`
  with `F.edgeSpan` on covering edges.

## Main results

- `PaperLib.KhovanovHomotopy.cubeCompIso_assoc`: cocycle pentagon for `cubeCompIso` under
  `3`-cube coherence.
- `PaperLib.KhovanovHomotopy.SwapReachable.cubeCompIso_comp`: swap-reachability of
  `cubeCompIso` after undoing path concatenation.
- `PaperLib.KhovanovHomotopy.pathAppendIso_inv_congr_left`,
  `PaperLib.KhovanovHomotopy.pathAppendIso_inv_singleton_rho`,
  `PaperLib.KhovanovHomotopy.pathAppendIso_inv_cons_conj`: inverse concatenation identities for
  strict-inclusion span comparison.

## References

* T. Lawson, R. Lipshitz, and S. Sarkar, *Khovanov homotopy type, Burnside category and products*,
  Geom. Topol. 24 (2020), doi:10.2140/gt.2020.24.623.
* R. Lipshitz and S. Sarkar, *A Khovanov stable homotopy type*, J. Amer. Math. Soc. 27 (2014),
  983–1042.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Bicategory Finset

namespace PaperLib.KhovanovHomotopy

/-! ### 1. Path Concatenation and Whiskering Compatibility with `SwapReachable` -/

private lemma sdiff_nil_eq {ι : Type*} [DecidableEq ι] (S : Finset ι) :
    S \ ([] : List ι).toFinset = S := by simp

private lemma sdiff_append_eq {ι : Type*} [DecidableEq ι] (S : Finset ι) (L₁ L₂ : List ι) :
    (S \ L₁.toFinset) \ L₂.toFinset = S \ (L₁ ++ L₂).toFinset := by
  ext x; simp only [Finset.mem_sdiff, List.toFinset_append, Finset.mem_union, not_or]; tauto

private lemma sdiff_toFinset_eq {α : Type*} [DecidableEq α] {T S₁ S₂ : Finset α} (h₁ : S₁ ⊆ T)
    (h₂ : S₂ ⊆ T) (h : T \ S₁ = T \ S₂) : S₁ = S₂ := by
  simpa [Finset.sdiff_sdiff_eq_self h₁, Finset.sdiff_sdiff_eq_self h₂] using congrArg (T \ ·) h

private abbrev BCF (n : ℕ) := BurnsideCubeFunctor n

private abbrev FS (n : ℕ) := Finset (Fin n)

private abbrev LFin (n : ℕ) := List (Fin n)

private abbrev Obj {n : ℕ} (F : BCF n) (S : FS n) : BurnsideTwoCat := F.obj (OrderDual.toDual S)

private abbrev PCond {n : ℕ} (T S : FS n) (L : LFin n) : Prop := CubePathCond T S L

private abbrev pSpan {n : ℕ} (F : BCF n) {T S : FS n} (L : LFin n) (h : PCond T S L) :
    Obj F T ⟶ Obj F S := pathSpanAt F L h

private lemma ec {n : ℕ} {S : FS n} {a : Fin n} (h : a ∈ S) : S.erase a ⋖ S :=
  erase_covBy_of_mem h

private lemma pNil {n : ℕ} {F : BCF n} {T : FS n} (h : PCond T T []) :
    pSpan F [] h = 𝟙 (Obj F T) := pathSpanAt_nil h

private lemma pCons {n : ℕ} {F : BCF n} {T S : FS n} {a : Fin n} {L' : LFin n}
    (h : PCond T S (a :: L')) :
    pSpan F (a :: L') h = F.edgeSpan (ec (h.2.1 a List.mem_cons_self)) ≫ pSpan F L' h.tail :=
  pathSpanAt_cons h

private lemma ec2 {n : ℕ} {S : FS n} {a b : Fin n} (hab : a ≠ b) (hb : b ∈ S) :
    (S.erase a).erase b ⋖ S.erase a := ec (Finset.mem_erase.mpr ⟨hab.symm, hb⟩)

private lemma edgeCompEq {n : ℕ} (F : BCF n) {M₁ M₂ T₂ S : FS n} (hM : M₁ = M₂) (h₁ : M₁ ⋖ T₂)
    (h₂ : M₂ ⋖ T₂) (L : LFin n) (h₁' : PCond M₁ S L) (h₂' : PCond M₂ S L) :
    F.edgeSpan h₁ ≫ pSpan F L h₁' = F.edgeSpan h₂ ≫ pSpan F L h₂' := by subst hM; rfl

private def unitIso {C : Type*} [Bicategory C] {a b : C} {u : a ⟶ a} (hu : u = 𝟙 a)
    (f : a ⟶ b) : u ≫ f ≅ f := eqToIso (congrArg (· ≫ f) hu) ≪≫ λ_ f

private def consIso {C : Type*} [Bicategory C] {a b c d : C} {e : a ⟶ b} {p₁ : b ⟶ c}
    {u : a ⟶ c} (hu : u = e ≫ p₁) (p₂ : c ⟶ d) {p₁₂ : b ⟶ d} (β : p₁ ≫ p₂ ≅ p₁₂) {w : a ⟶ d}
    (hw : w = e ≫ p₁₂) : u ≫ p₂ ≅ w :=
  eqToIso (congrArg (· ≫ p₂) hu) ≪≫ α_ e p₁ p₂ ≪≫ whiskerLeftIso e β ≪≫ eqToIso hw.symm

private lemma unitIso_assoc {C : Type*} [Bicategory C] {a b c : C} {u : a ⟶ a} (hu : u = 𝟙 a)
    (f : a ⟶ b) (g : b ⟶ c) {fg : a ⟶ c} (α : f ≫ g ≅ fg) :
    (α_ u f g).hom ≫ u ◁ α.hom ≫ (unitIso hu fg).hom = (unitIso hu f).hom ▷ g ≫ α.hom := by
  subst hu; simp only [unitIso, Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.id_comp]
  rw [leftUnitor_naturality, ← Category.assoc, leftUnitor_comp, Iso.hom_inv_id_assoc]

private lemma consIso_assoc {C : Type*} [Bicategory C] {a b c d x : C} {e : a ⟶ b} {p₁ : b ⟶ c}
    {u₁ : a ⟶ c} (hu₁ : u₁ = e ≫ p₁) (p₂ : c ⟶ d) (p₃ : d ⟶ x) {p₂₃ : c ⟶ x} (β₂₃ : p₂ ≫ p₃ ≅ p₂₃)
    {p₁₂ : b ⟶ d} (β₁₂ : p₁ ≫ p₂ ≅ p₁₂) {u₁₂ : a ⟶ d} (hu₁₂ : u₁₂ = e ≫ p₁₂) {p₁₂₃₁ p₁₂₃₂ : b ⟶ x}
    (hp : p₁₂₃₁ = p₁₂₃₂) (β₁_₂₃ : p₁ ≫ p₂₃ ≅ p₁₂₃₂) (β₁₂_₃ : p₁₂ ≫ p₃ ≅ p₁₂₃₁) {w₁ w₂ : a ⟶ x}
    (hw₁ : w₁ = e ≫ p₁₂₃₁) (hw₂ : w₂ = e ≫ p₁₂₃₂)
    (ih : (α_ p₁ p₂ p₃).hom ≫ p₁ ◁ β₂₃.hom ≫ β₁_₂₃.hom = β₁₂.hom ▷ p₃ ≫ β₁₂_₃.hom ≫ eqToHom hp) :
    (α_ u₁ p₂ p₃).hom ≫ u₁ ◁ β₂₃.hom ≫ (consIso hu₁ p₂₃ β₁_₂₃ hw₂).hom =
      (consIso hu₁ p₂ β₁₂ hu₁₂).hom ▷ p₃ ≫ (consIso hu₁₂ p₃ β₁₂_₃ hw₁).hom ≫
      eqToHom (by subst hw₁ hw₂ hp; rfl) := by
  subst hu₁ hu₁₂ hw₁ hw₂ hp
  simp only [consIso, Iso.trans_hom, eqToIso.hom, whiskerLeftIso_hom, eqToHom_refl,
    Category.id_comp, Category.comp_id, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% (associator_naturality_right e p₁ β₂₃.hom),
    reassoc_of% (pentagon e p₁ p₂ p₃).symm, ← whiskerLeft_comp, ← whiskerLeft_comp, ih,
    eqToHom_refl, Category.comp_id, whiskerLeft_comp, ← associator_naturality_middle_assoc]

/-- Concatenation validity condition for `L₁ ++ L₂`. -/
lemma CubePathCond.append {n : ℕ} {T M S : Finset (Fin n)} {L₁ L₂ : List (Fin n)}
    (h₁ : CubePathCond T M L₁) (h₂ : CubePathCond M S L₂) : CubePathCond T S (L₁ ++ L₂) :=
  ⟨List.nodup_append.mpr ⟨h₁.1, h₂.1, fun a ha _ hb e ↦ (Finset.mem_sdiff.mp
    (h₁.2.2 ▸ h₂.2.1 a (e ▸ hb))).2 (List.mem_toFinset.mpr ha)⟩, fun c hc ↦
    (List.mem_append.mp hc).elim (h₁.2.1 c) fun hc₂ ↦ (Finset.mem_sdiff.mp (h₁.2.2 ▸ h₂.2.1 c
    hc₂)).1, by rw [← sdiff_append_eq, h₁.2.2, h₂.2.2]⟩

/-- Canonical `2`-isomorphism `pathSpanAt F L₁ ≫ pathSpanAt F L₂ ≅ pathSpanAt F (L₁ ++ L₂)`. -/
def pathAppendIso {n : ℕ} (F : BurnsideCubeFunctor n) :
    ∀ {T M S : Finset (Fin n)} (L₁ L₂ : List (Fin n)) (h₁ : CubePathCond T M L₁)
      (h₂ : CubePathCond M S L₂) (h₁₂ : CubePathCond T S (L₁ ++ L₂)),
      pathSpanAt F L₁ h₁ ≫ pathSpanAt F L₂ h₂ ≅ pathSpanAt F (L₁ ++ L₂) h₁₂
  | T, _, _, [], L₂, h₁, h₂, _ => by
    have hTM : T = _ := (sdiff_nil_eq T).symm.trans h₁.2.2
    subst hTM
    exact unitIso (pathSpanAt_nil h₁) _
  | _, _, _, a :: L₁', L₂, h₁, h₂, h₁₂ => consIso (pathSpanAt_cons h₁) (pSpan F L₂ h₂)
    (pathAppendIso F L₁' L₂ h₁.tail h₂ h₁₂.tail) (pathSpanAt_cons h₁₂)

private abbrev appIso {n : ℕ} (F : BCF n) {T M S : FS n} (L₁ L₂ : LFin n) (h₁ : PCond T M L₁)
    (h₂ : PCond M S L₂) (h₁₂ : PCond T S (L₁ ++ L₂)) :
    pSpan F L₁ h₁ ≫ pSpan F L₂ h₂ ≅ pSpan F (L₁ ++ L₂) h₁₂ :=
  pathAppendIso F L₁ L₂ h₁ h₂ h₁₂

private lemma appIso_assoc {n : ℕ} (F : BCF n) : ∀ {T M L S : FS n} (L₁ L₂ L₃ : LFin n)
    (h₁ : PCond T M L₁) (h₂ : PCond M L L₂) (h₃ : PCond L S L₃) (h₁₂ : PCond T L (L₁ ++ L₂))
    (h₂₃ : PCond M S (L₂ ++ L₃)) (h₁₂₃₁ : PCond T S ((L₁ ++ L₂) ++ L₃))
    (h₁₂₃₂ : PCond T S (L₁ ++ (L₂ ++ L₃))),
    (α_ (pSpan F L₁ h₁) (pSpan F L₂ h₂) (pSpan F L₃ h₃)).hom ≫
      pSpan F L₁ h₁ ◁ (appIso F L₂ L₃ h₂ h₃ h₂₃).hom ≫ (appIso F L₁ (L₂ ++ L₃) h₁ h₂₃ h₁₂₃₂).hom =
      (appIso F L₁ L₂ h₁ h₂ h₁₂).hom ▷ pSpan F L₃ h₃ ≫
      (appIso F (L₁ ++ L₂) L₃ h₁₂ h₃ h₁₂₃₁).hom ≫
      eqToHom (pathSpanAt_congr (List.append_assoc L₁ L₂ L₃) h₁₂₃₁ h₁₂₃₂)
  | T, M, _, _, [], L₂, L₃, h₁, h₂, h₃, _, h₂₃, _, _ => by
    have hTM : T = M := (sdiff_nil_eq T).symm.trans h₁.2.2; subst hTM
    simpa [appIso, pathAppendIso, eqToHom_refl, Category.comp_id] using
      unitIso_assoc (pathSpanAt_nil h₁) _ _ (appIso F L₂ L₃ h₂ h₃ h₂₃)
  | _, _, _, _, a :: L₁', L₂, L₃, h₁, h₂, h₃, h₁₂, h₂₃, h₁₂₃₁, h₁₂₃₂ =>
    consIso_assoc (pathSpanAt_cons h₁) (pSpan F L₂ h₂) (pSpan F L₃ h₃) (appIso F L₂ L₃ h₂ h₃ h₂₃)
      (appIso F L₁' L₂ h₁.tail h₂ h₁₂.tail) (pathSpanAt_cons h₁₂)
      (pathSpanAt_congr (List.append_assoc L₁' L₂ L₃) _ _)
      (appIso F L₁' (L₂ ++ L₃) h₁.tail h₂₃ h₁₂₃₂.tail)
      (appIso F (L₁' ++ L₂) L₃ h₁₂.tail h₃ h₁₂₃₁.tail) (pathSpanAt_cons h₁₂₃₁)
      (pathSpanAt_cons h₁₂₃₂)
      (appIso_assoc F L₁' L₂ L₃ h₁.tail h₂ h₃ h₁₂.tail h₂₃ h₁₂₃₁.tail h₁₂₃₂.tail)

private lemma unitIso_wl {C : Type*} [Bicategory C] {a b : C} {u : a ⟶ a} (hu : u = 𝟙 a)
    {f g : a ⟶ b} (α : f ⟶ g) : (unitIso hu f).inv ≫ u ◁ α ≫ (unitIso hu g).hom = α := by
  subst hu; simp only [unitIso, Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom,
    eqToHom_refl, Category.comp_id, Category.id_comp]
  rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]

private lemma consIso_wl {C : Type*} [Bicategory C] {a b c d : C} {e : a ⟶ b} {p₁ : b ⟶ c}
    {u : a ⟶ c} (hu : u = e ≫ p₁) {p₂ p₂' : c ⟶ d} (α : p₂ ⟶ p₂') {p₁₂ p₁₂' : b ⟶ d}
    (β₁ : p₁ ≫ p₂ ≅ p₁₂) (β₂ : p₁ ≫ p₂' ≅ p₁₂') {w₁ w₂ : a ⟶ d} (hw₁ : w₁ = e ≫ p₁₂)
    (hw₂ : w₂ = e ≫ p₁₂') : (consIso hu p₂ β₁ hw₁).inv ≫ u ◁ α ≫ (consIso hu p₂' β₂ hw₂).hom =
      eqToHom hw₁ ≫ e ◁ (β₁.inv ≫ p₁ ◁ α ≫ β₂.hom) ≫ eqToHom hw₂.symm := by
  subst hu hw₁ hw₂; simp only [consIso, Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom,
    whiskerLeftIso_inv, whiskerLeftIso_hom, eqToHom_refl, Category.comp_id, Category.id_comp,
    whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% (associator_naturality_right e p₁ α)]; simp only [Iso.inv_hom_id_assoc]

private lemma swIso_wl {n : ℕ} (F : BCF n) : ∀ {T M S : FS n} (L₁ : LFin n) (h₁ : PCond T M L₁)
    {L₂ L₂' : LFin n} {h₂ : PCond M S L₂} {h₂' : PCond M S L₂'}
    {α : pSpan F L₂ h₂ ⟶ pSpan F L₂' h₂'} (_ : SwapReachable F h₂ h₂' α)
    (h₁₂ : PCond T S (L₁ ++ L₂)) (h₁₂' : PCond T S (L₁ ++ L₂')), SwapReachable F h₁₂ h₁₂'
      ((appIso F L₁ L₂ h₁ h₂ h₁₂).inv ≫ pSpan F L₁ h₁ ◁ α ≫ (appIso F L₁ L₂' h₁ h₂' h₁₂').hom)
  | T, M, _, [], h₁, _, _, _, _, α, hα, _, _ => by
    have hTM : T = M := (sdiff_nil_eq T).symm.trans h₁.2.2; subst hTM
    dsimp only [appIso, pathAppendIso]
    rw [unitIso_wl (pathSpanAt_nil h₁) α]; exact hα
  | _, _, _, a :: L₁', h₁, _, _, _, _, _, hα, h₁₂, h₁₂' => by
    have ih := swIso_wl F L₁' h₁.tail hα h₁₂.tail h₁₂'.tail
    dsimp only [appIso, pathAppendIso]
    rw [consIso_wl (pathSpanAt_cons h₁) _ (appIso F L₁' _ h₁.tail _ h₁₂.tail)
      (appIso F L₁' _ h₁.tail _ h₁₂'.tail) (pathSpanAt_cons h₁₂) (pathSpanAt_cons h₁₂')]
    exact SwapReachable.whiskerLeft_edge F a (ec (h₁.2.1 a List.mem_cons_self)) h₁₂ h₁₂' ih

private lemma swIso_wrEq {n : ℕ} (F : BCF n) {T M S : FS n} {L₁ L₁' : LFin n} (hL : L₁ = L₁')
    (h₁ : PCond T M L₁) (h₁' : PCond T M L₁') (L₂ : LFin n) (h₂ : PCond M S L₂)
    (h₁₂ : PCond T S (L₁ ++ L₂)) (h₁'₂ : PCond T S (L₁' ++ L₂)) : SwapReachable F h₁₂ h₁'₂
      ((appIso F L₁ L₂ h₁ h₂ h₁₂).inv ≫ eqToHom (pathSpanAt_congr hL h₁ h₁') ▷ pSpan F L₂ h₂ ≫
        (appIso F L₁' L₂ h₁' h₂ h₁'₂).hom) := by
  subst hL; simpa using SwapReachable.congr rfl h₁₂ h₁'₂

private lemma pentInv {C : Type*} [Bicategory C] {a b c d e : C} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) (k : d ⟶ e) : f ◁ (α_ g h k).inv ≫ (α_ f (g ≫ h) k).inv ≫ (α_ f g h).inv ▷ k =
      (α_ f g (h ≫ k)).inv ≫ (α_ (f ≫ g) h k).inv := by
  rw [← cancel_epi ((α_ (f ≫ g) h k).hom ≫ (α_ f g (h ≫ k)).hom)]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id]
  rw [reassoc_of% (pentagon f g h k).symm, reassoc_of% (whiskerLeft_comp f _ _).symm,
    Iso.hom_inv_id, whiskerLeft_id, Category.id_comp, Iso.hom_inv_id_assoc, ← comp_whiskerRight,
    Iso.hom_inv_id, id_whiskerRight]

private lemma consIso_twoWR {n : ℕ} (F : BCF n) {T T₁ T₂ M₁ M₂ M S : FS n} (hM : M₁ = M₂)
    (h₁ : M₁ ⋖ T₁) (h₁' : T₁ ⋖ T) (h₂ : M₁ ⋖ T₂) (h₂' : T₂ ⋖ T) (h₂o : M₂ ⋖ T₂)
    {L₁ L₂ : LFin n} (h'₁ : PCond M₁ M L₁) (h'₂ : PCond M₂ M L₁) (hL₂ : PCond M S L₂)
    (h₁₂ : PCond M₁ S (L₁ ++ L₂)) (h₂₂ : PCond M₂ S (L₁ ++ L₂))
    {p₁ : Obj F T₁ ⟶ Obj F M} (hp₁ : p₁ = F.edgeSpan h₁ ≫ pSpan F L₁ h'₁)
    {u₁ : Obj F T ⟶ Obj F M} (hu₁ : u₁ = F.edgeSpan h₁' ≫ p₁)
    {w₁ : Obj F T₁ ⟶ Obj F S} (hw₁ : w₁ = F.edgeSpan h₁ ≫ pSpan F (L₁ ++ L₂) h₁₂)
    {v₁ : Obj F T ⟶ Obj F S} (hv₁ : v₁ = F.edgeSpan h₁' ≫ w₁)
    {p₂' : Obj F T₂ ⟶ Obj F M} (hp₂' : p₂' = F.edgeSpan h₂o ≫ pSpan F L₁ h'₂)
    {u₂ : Obj F T ⟶ Obj F M} (hu₂ : u₂ = F.edgeSpan h₂' ≫ p₂')
    {w₂ : Obj F T₂ ⟶ Obj F S} (hw₂ : w₂ = F.edgeSpan h₂o ≫ pSpan F (L₁ ++ L₂) h₂₂)
    {v₂ : Obj F T ⟶ Obj F S} (hv₂ : v₂ = F.edgeSpan h₂' ≫ w₂) :
    (consIso hu₁ (pSpan F L₂ hL₂) (consIso hp₁ (pSpan F L₂ hL₂) (appIso F L₁ L₂ h'₁ hL₂ h₁₂) hw₁)
      hv₁).inv ≫ (eqToHom (by subst hu₁ hp₁; rfl) ≫
      (twoStepFaceIso F h₁ h₁' h₂ h₂' (pSpan F L₁ h'₁)).hom ≫ eqToHom (by subst hM hu₂ hp₂'; rfl)) ▷
      pSpan F L₂ hL₂ ≫ (consIso hu₂ (pSpan F L₂ hL₂) (consIso hp₂' (pSpan F L₂ hL₂)
      (appIso F L₁ L₂ h'₂ hL₂ h₂₂) hw₂) hv₂).hom = eqToHom (by subst hv₁ hw₁; rfl) ≫
      (twoStepFaceIso F h₁ h₁' h₂ h₂' (pSpan F (L₁ ++ L₂) h₁₂)).hom ≫
      eqToHom (by subst hM hv₂ hw₂; rfl) := by
  subst hM hp₁ hu₁ hw₁ hv₁ hp₂' hu₂ hw₂ hv₂
  let e₁' := F.edgeSpan h₁'; let e₁ := F.edgeSpan h₁; let e₂' := F.edgeSpan h₂'
  let e₂ := F.edgeSpan h₂; let R₁ := pSpan F L₁ h'₁; let p₂ := pSpan F L₂ hL₂
  let β₁ := appIso F L₁ L₂ h'₁ hL₂ h₁₂; let φ := F.faceIso h₁ h₁' h₂ h₂'
  simp only [consIso, twoStepFaceIso_hom, Iso.trans_inv, Iso.trans_hom,
    eqToIso.inv, eqToIso.hom, whiskerLeftIso_inv, whiskerLeftIso_hom,
    eqToHom_refl, Category.comp_id, Category.id_comp, comp_whiskerRight, whiskerLeft_comp,
    Category.assoc]
  have ha1 : e₁' ◁ (e₁ ◁ β₁.inv) ≫ (α_ e₁' e₁ (R₁ ≫ p₂)).inv =
      (α_ e₁' e₁ _).inv ≫ (e₁' ≫ e₁) ◁ β₁.inv := (cancel_mono (α_ e₁' e₁ (R₁ ≫ p₂)).hom).mp
    (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
      associator_naturality_right, ← Category.assoc, Iso.inv_hom_id, Category.id_comp])
  have hnat1 : (α_ (e₁' ≫ e₁) R₁ p₂).inv ≫ (φ.hom ▷ R₁) ▷ p₂ ≫ (α_ (e₂' ≫ e₂) R₁ p₂).hom =
      φ.hom ▷ (R₁ ≫ p₂) := (cancel_epi (α_ (e₁' ≫ e₁) R₁ p₂).hom).mp
    (by rw [Iso.hom_inv_id_assoc, associator_naturality_left])
  rw [reassoc_of% (pentInv e₁' e₁ R₁ p₂), reassoc_of% (pentagon e₂' e₂ R₁ p₂), reassoc_of% hnat1,
    reassoc_of% ha1, (associator_naturality_right e₂' e₂ β₁.hom).symm,
    reassoc_of% (whisker_exchange φ.hom β₁.inv), ← Category.assoc ((e₂' ≫ e₂) ◁ β₁.inv),
    ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

private lemma consIso_wr {C : Type*} [Bicategory C] {a b c d : C} {e : a ⟶ b} {p₁ p₁' : b ⟶ c}
    (α : p₁ ⟶ p₁') {u₁ : a ⟶ c} (hu₁ : u₁ = e ≫ p₁) {u₁' : a ⟶ c} (hu₁' : u₁' = e ≫ p₁')
    (p₂ : c ⟶ d) {p₁₂ : b ⟶ d} (β : p₁ ≫ p₂ ≅ p₁₂) {w₁ : a ⟶ d} (hw₁ : w₁ = e ≫ p₁₂)
    {p₁'₂ : b ⟶ d} (β' : p₁' ≫ p₂ ≅ p₁'₂) {w₁' : a ⟶ d} (hw₁' : w₁' = e ≫ p₁'₂) :
    (consIso hu₁ p₂ β hw₁).inv ≫ (eqToHom hu₁ ≫ e ◁ α ≫ eqToHom hu₁'.symm) ▷ p₂ ≫
      (consIso hu₁' p₂ β' hw₁').hom = eqToHom hw₁ ≫ e ◁ (β.inv ≫ α ▷ p₂ ≫ β'.hom) ≫
      eqToHom hw₁'.symm := by
  subst hu₁ hu₁' hw₁ hw₁'; simp only [consIso, Iso.trans_inv, Iso.trans_hom, eqToIso.inv,
    eqToIso.hom, whiskerLeftIso_inv, whiskerLeftIso_hom, eqToHom_refl, Category.comp_id,
    Category.id_comp, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% (associator_naturality_middle e α p₂)]; simp only [Iso.inv_hom_id_assoc]

private lemma appIso_congrL_hom {n : ℕ} (F : BCF n) {T M S : FS n} {L₁ L₁' L₂ : LFin n}
    (hL : L₁ = L₁') (h₁ : PCond T M L₁) (h₁' : PCond T M L₁') (h₂ : PCond M S L₂)
    (h₁₂ : PCond T S (L₁ ++ L₂)) (h₁'₂ : PCond T S (L₁' ++ L₂)) :
    (appIso F L₁ L₂ h₁ h₂ h₁₂).hom =
      eqToHom (pathSpanAt_congr hL h₁ h₁') ▷ pSpan F L₂ h₂ ≫ (appIso F L₁' L₂ h₁' h₂ h₁'₂).hom ≫
      eqToHom (pathSpanAt_congr (by rw [hL]) h₁'₂ h₁₂) := by subst hL; simp

private lemma swIso_wrStep {n : ℕ} (F : BCF n) : ∀ {T M S : FS n} (L₁ : LFin n) (i : ℕ)
    (h₁ : PCond T M L₁) (L₂ : LFin n) (h₂ : PCond M S L₂) (h₁₂ : PCond T S (L₁ ++ L₂))
    (h₁'₂ : PCond T S (swapAdj L₁ i ++ L₂)), SwapReachable F h₁₂ h₁'₂
      ((appIso F L₁ L₂ h₁ h₂ h₁₂).inv ≫ (swapAdjSpanIso F L₁ i h₁).hom ▷ pSpan F L₂ h₂ ≫
        (appIso F (swapAdj L₁ i) L₂ (h₁.swap i) h₂ h₁'₂).hom)
  | _, _, _, [], i, h₁, L₂, h₂, h₁₂, h₁'₂ => by
    rw [swapAdjSpanIso_nil_hom]; exact swIso_wrEq F (swapAdj_nil i).symm h₁ _ L₂ h₂ h₁₂ h₁'₂
  | _, _, _, [a], i, h₁, L₂, h₂, h₁₂, h₁'₂ => by
    rw [swapAdjSpanIso_singleton_hom]
    exact swIso_wrEq F (swapAdj_singleton a i).symm h₁ _ L₂ h₂ h₁₂ h₁'₂
  | T, M, S, a :: b :: L₁', 0, h₁, L₂, h₂, h₁₂, h₁'₂ => by
    have ha := h₁.2.1 a List.mem_cons_self; have hb := h₁.2.1 b (by simp)
    have hab : a ≠ b := fun e ↦ (List.nodup_cons.mp h₁.1).1 (e ▸ List.mem_cons_self)
    have hM : (T.erase a).erase b = (T.erase b).erase a := Finset.erase_right_comm
    have h_b : (T.erase a).erase b ⋖ T.erase b := hM ▸ ec2 hab.symm ha
    have h' := h₁.tail.tail; have h12' := h₁₂.tail.tail
    have hsw : PCond T M (b :: a :: L₁') := h₁.swap 0
    have hEq_ba : swapAdj (a :: b :: L₁') 0 ++ L₂ = b :: a :: (L₁' ++ L₂) := by
      rw [swapAdj_zero_cons]; rfl
    have h1'2_ba : PCond T S (b :: a :: (L₁' ++ L₂)) := hEq_ba ▸ h₁'₂
    rw [appIso_congrL_hom F (swapAdj_zero_cons a b L₁') (h₁.swap 0) hsw h₂ h₁'₂ h1'2_ba,
      swapAdjSpanIso_zero_hom F h₁ rfl (ec2 hab hb) (ec ha) h_b (ec hb) h']
    simp only [comp_whiskerRight, Category.assoc]
    have hEdgeMid : F.edgeSpan (ec hb) ≫ (F.edgeSpan h_b ≫ pSpan F L₁' h') =
        pSpan F (b :: a :: L₁') hsw := by
      rw [pCons, pCons]; congr 1
      exact edgeCompEq F hM h_b (ec2 hab.symm ha) L₁' h' _
    rw [reassoc_of% (by simp only [← comp_whiskerRight, eqToHom_trans] :
      eqToHom (hEdgeMid.trans (pathSpanAt_congr (swapAdj_zero_cons a b L₁').symm hsw (h₁.swap 0))) ▷
          pSpan F L₂ h₂ ≫
        eqToHom (pathSpanAt_congr (swapAdj_zero_cons a b L₁') (h₁.swap 0) hsw) ▷ pSpan F L₂ h₂ =
      eqToHom hEdgeMid ▷ pSpan F L₂ h₂)]
    rw [reassoc_of% (by simp only [comp_whiskerRight] :
      eqToHom (by rw [pCons, pCons] :
          pSpan F (a :: b :: L₁') h₁ =
            F.edgeSpan (ec ha) ≫ (F.edgeSpan (ec2 hab hb) ≫ pSpan F L₁' h')) ▷
          pSpan F L₂ h₂ ≫
        (twoStepFaceIso F (ec2 hab hb) (ec ha) h_b (ec hb) (pSpan F L₁' h')).hom ▷ pSpan F L₂ h₂ ≫
        eqToHom hEdgeMid ▷ pSpan F L₂ h₂ =
      (eqToHom (by rw [pCons, pCons]) ≫
        (twoStepFaceIso F (ec2 hab hb) (ec ha) h_b (ec hb) (pSpan F L₁' h')).hom ≫
        eqToHom hEdgeMid) ▷ pSpan F L₂ h₂)]
    dsimp only [appIso, pathAppendIso]
    rw [reassoc_of% (consIso_twoWR F hM (ec2 hab hb) (ec ha) h_b (ec hb) (ec2 hab.symm ha) h' _
      h₂ h12' h1'2_ba.tail.tail (pathSpanAt_cons h₁.tail) (pathSpanAt_cons h₁)
      (pathSpanAt_cons h₁₂.tail) (pathSpanAt_cons h₁₂) (pathSpanAt_cons hsw.tail)
      (pathSpanAt_cons hsw) (pathSpanAt_cons h1'2_ba.tail) (pathSpanAt_cons h1'2_ba))]
    have h₁₂a : PCond T S (a :: b :: (L₁' ++ L₂)) := h₁₂
    have hs : SwapReachable F h₁₂ h₁'₂ _ :=
      SwapReachable.trans (SwapReachable.congr rfl h₁₂ h₁₂a)
        (SwapReachable.trans (SwapReachable.step 0 h₁₂a)
          (SwapReachable.congr (by rw [swapAdj_zero_cons, swapAdj_zero_cons]; rfl) _ h₁'₂))
    rw [swapAdjSpanIso_zero_hom F h₁₂a rfl (ec2 hab hb) (ec ha) h_b (ec hb) h12'] at hs
    simpa only [Category.assoc, eqToHom_refl, Category.id_comp, Category.comp_id,
      eqToHom_trans] using hs
  | _, _, _, x :: xs, i + 1, h₁, L₂, h₂, h₁₂, h₁'₂ => by
    have hcov := ec (h₁.2.1 x List.mem_cons_self)
    have hsw : PCond _ _ (x :: swapAdj xs i) := h₁.swap (i + 1)
    have hEq_s : swapAdj (x :: xs) (i + 1) ++ L₂ = x :: (swapAdj xs i ++ L₂) := by
      rw [swapAdj_succ_cons]; rfl
    have h1'2_s : PCond _ _ (x :: (swapAdj xs i ++ L₂)) := hEq_s ▸ h₁'₂
    rw [appIso_congrL_hom F (swapAdj_succ_cons x xs i) (h₁.swap (i + 1)) hsw h₂ h₁'₂ h1'2_s,
      swapAdjSpanIso_succ_hom F i h₁ hcov h₁.tail]
    simp only [comp_whiskerRight, Category.assoc]
    rw [reassoc_of% (by simp only [← comp_whiskerRight, eqToHom_trans] :
      eqToHom (Eq.trans (pCons hsw).symm
        (pathSpanAt_congr (swapAdj_succ_cons x xs i).symm hsw (h₁.swap (i + 1)))) ▷ pSpan F L₂ h₂ ≫
      eqToHom (pathSpanAt_congr (swapAdj_succ_cons x xs i) (h₁.swap (i + 1)) hsw) ▷
        pSpan F L₂ h₂ =
      eqToHom (pCons hsw).symm ▷ pSpan F L₂ h₂)]
    rw [reassoc_of% (by simp only [comp_whiskerRight] :
      eqToHom (pathSpanAt_cons h₁) ▷ pSpan F L₂ h₂ ≫
        (F.edgeSpan hcov ◁ (swapAdjSpanIso F xs i h₁.tail).hom) ▷ pSpan F L₂ h₂ ≫
        eqToHom (pathSpanAt_cons hsw).symm ▷ pSpan F L₂ h₂ =
      (eqToHom (pathSpanAt_cons h₁) ≫ F.edgeSpan hcov ◁ (swapAdjSpanIso F xs i h₁.tail).hom ≫
        eqToHom (pathSpanAt_cons hsw).symm) ▷ pSpan F L₂ h₂)]
    dsimp only [appIso, pathAppendIso]
    rw [reassoc_of% (consIso_wr (swapAdjSpanIso F xs i _).hom (pathSpanAt_cons h₁)
      (pathSpanAt_cons hsw) (pSpan F L₂ h₂) (appIso F xs L₂ _ h₂ h₁₂.tail) (pathSpanAt_cons h₁₂)
      (appIso F (swapAdj xs i) L₂ _ h₂ h1'2_s.tail) (pathSpanAt_cons h1'2_s))]
    exact SwapReachable.trans
      (SwapReachable.whiskerLeft_edge F x hcov h₁₂ h1'2_s (swIso_wrStep F xs i _ L₂ h₂ _ _))
      (SwapReachable.congr hEq_s.symm h1'2_s h₁'₂)

private lemma swIso_wr {n : ℕ} (F : BCF n) {T M S : FS n} {L₁ L₁' : LFin n} {h₁ : PCond T M L₁}
    {h₁' : PCond T M L₁'} {α : pSpan F L₁ h₁ ⟶ pSpan F L₁' h₁'} (hα : SwapReachable F h₁ h₁' α)
    (L₂ : LFin n) (h₂ : PCond M S L₂) (h₁₂ : PCond T S (L₁ ++ L₂))
    (h₁'₂ : PCond T S (L₁' ++ L₂)) : SwapReachable F h₁₂ h₁'₂ ((appIso F L₁ L₂ h₁ h₂ h₁₂).inv ≫
      α ▷ pSpan F L₂ h₂ ≫ (appIso F L₁' L₂ h₁' h₂ h₁'₂).hom) := by
  induction hα with
  | congr hL h₁ h₁' => exact swIso_wrEq F hL h₁ h₁' L₂ h₂ h₁₂ h₁'₂
  | step i h => exact swIso_wrStep F _ i h L₂ h₂ h₁₂ h₁'₂
  | @trans _ _ _ _ h₁b _ _ _ _ _ ih₁ ih₂ =>
    have h₁b₂ := CubePathCond.append h₁b h₂
    simpa only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc] using
      SwapReachable.trans (ih₁ h₁₂ h₁b₂) (ih₂ h₁b₂ h₁'₂)

/-! ### 2. Canonical Sorted Cube Spans and Mac Lane Cocycle Pentagon -/

/-- Sorted-difference validity condition for `S ⊆ T`. -/
lemma CubePathCond.cube {n : ℕ} {S T : Finset (Fin n)} (hST : S ⊆ T) :
    CubePathCond T S ((T \ S).sort (· ≤ ·)) := by
  refine ⟨(T \ S).sort_nodup _, fun _ hc ↦ (Finset.mem_sdiff.mp ((Finset.mem_sort _).mp hc)).1, ?_⟩
  rw [show ((T \ S).sort (· ≤ ·)).toFinset = T \ S by ext x; simp, Finset.sdiff_sdiff_eq_self hST]

private lemma sortCube {n : ℕ} {S M T : FS n} (hSM : S ⊆ M) (hMT : M ⊆ T) :
    (((T \ M).sort (· ≤ ·) ++ (M \ S).sort (· ≤ ·)).toFinset).sort (· ≤ ·) =
      (T \ S).sort (· ≤ ·) :=
  let h₁₂ := CubePathCond.append (CubePathCond.cube hMT) (CubePathCond.cube hSM)
  congrArg (Finset.sort · (· ≤ ·)) (sdiff_toFinset_eq (fun c hc ↦ h₁₂.2.1 c
    (List.mem_toFinset.mp hc)) Finset.sdiff_subset
    (h₁₂.2.2.trans (Finset.sdiff_sdiff_eq_self (hSM.trans hMT)).symm))

/-- Canonical correspondence span `F(T) ⟶ F(S)` for any subset inclusion `S ⊆ T` in the cube,
defined by sorting `T \ S` in ascending coordinate order. -/
@[expose] def cubeSpan {n : ℕ} (F : BurnsideCubeFunctor n) {S T : Finset (Fin n)} (hST : S ⊆ T) :
    F.obj (OrderDual.toDual T) ⟶ F.obj (OrderDual.toDual S) :=
  pathSpanAt F ((T \ S).sort (· ≤ ·)) (CubePathCond.cube hST)

/-- The canonical sorted cube span on a reflexive inclusion `S ⊆ S` is the identity span. -/
@[simp] theorem cubeSpan_self {n : ℕ} (F : BurnsideCubeFunctor n) {S : Finset (Fin n)}
    (h : S ⊆ S) : cubeSpan F h = 𝟙 (F.obj (OrderDual.toDual S)) := by
  have hnil : (S \ S).sort (· ≤ ·) = [] := by simp
  exact (pathSpanAt_congr hnil (CubePathCond.cube h)
    ⟨List.nodup_nil, fun _ hm ↦ absurd hm List.not_mem_nil, by simp⟩).trans (pathSpanAt_nil _)

/-- Canonical `2`-isomorphism `cubeSpan F hMT ≫ cubeSpan F hSM ≅ cubeSpan F (hSM.trans hMT)`
expressing functorial composition of canonical cube spans. -/
def cubeCompIso {n : ℕ} (F : BurnsideCubeFunctor n) {S M T : Finset (Fin n)}
    (hSM : S ⊆ M) (hMT : M ⊆ T) : cubeSpan F hMT ≫ cubeSpan F hSM ≅ cubeSpan F (hSM.trans hMT) :=
  let L₁ := (T \ M).sort (· ≤ ·); let L₂ := (M \ S).sort (· ≤ ·)
  let h₁₂ := CubePathCond.append (CubePathCond.cube hMT) (CubePathCond.cube hSM)
  appIso F L₁ L₂ (CubePathCond.cube hMT) (CubePathCond.cube hSM) h₁₂ ≪≫
    pathSpanAtSortIso F (L₁ ++ L₂) h₁₂ ≪≫
    eqToIso (pathSpanAt_congr (sortCube hSM hMT) _ (CubePathCond.cube (hSM.trans hMT)))

/-- Cocycle pentagon for `cubeCompIso`: when `F.IsThreeCubeCoherent`, the two ways to reassociate
and compose three canonical cube spans `S ⊆ M ⊆ L ⊆ T` coincide. -/
theorem cubeCompIso_assoc {n : ℕ} (F : BurnsideCubeFunctor n) (hF : F.IsThreeCubeCoherent)
    {S M L T : Finset (Fin n)} (hSM : S ⊆ M) (hML : M ⊆ L) (hLT : L ⊆ T) :
    (α_ (cubeSpan F hLT) (cubeSpan F hML) (cubeSpan F hSM)).hom ≫
        cubeSpan F hLT ◁ (cubeCompIso F hSM hML).hom ≫
        (cubeCompIso F (hSM.trans hML) hLT).hom =
      (cubeCompIso F hML hLT).hom ▷ cubeSpan F hSM ≫ (cubeCompIso F hSM (hML.trans hLT)).hom := by
  let L₁ := (T \ L).sort (· ≤ ·); let L₂ := (L \ M).sort (· ≤ ·); let L₃ := (M \ S).sort (· ≤ ·)
  let h₁ := CubePathCond.cube hLT; let h₂ := CubePathCond.cube hML; let h₃ := CubePathCond.cube hSM
  let h₁₂ := CubePathCond.append h₁ h₂; let h₂₃ := CubePathCond.append h₂ h₃
  let h₁₂₃₁ := CubePathCond.append h₁₂ h₃; let h₁₂₃₂ := CubePathCond.append h₁ h₂₃
  let hS₁₂ := CubePathCond.cube (hML.trans hLT); let hS₂₃ := CubePathCond.cube (hSM.trans hML)
  let hS₁₂₃ := CubePathCond.cube (hSM.trans (hML.trans hLT)); let A₁₂ := appIso F L₁ L₂ h₁ h₂ h₁₂
  let Φ := whiskerRightIso A₁₂ (pSpan F L₃ h₃) ≪≫ appIso F (L₁ ++ L₂) L₃ h₁₂ h₃ h₁₂₃₁
  have hRHS : SwapReachable F h₁₂₃₁ hS₁₂₃ (Φ.inv ≫ (cubeCompIso F hML hLT).hom ▷ pSpan F L₃ h₃ ≫
      (cubeCompIso F hSM (hML.trans hLT)).hom) := by
    dsimp only [Φ, cubeCompIso, cubeSpan]; simp only [Iso.trans_inv, Iso.trans_hom,
      whiskerRightIso_inv, eqToIso.hom, comp_whiskerRight, Category.assoc]
    rw [reassoc_of% (comp_whiskerRight A₁₂.inv A₁₂.hom _).symm, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
    simpa only [comp_whiskerRight, Category.assoc] using
      SwapReachable.trans
        (swIso_wr F (SwapReachable.trans (SwapReachable.pathSpanAtSortIso F _ h₁₂)
          (SwapReachable.congr (sortCube hML hLT) h₁₂.sort hS₁₂)) L₃ h₃ h₁₂₃₁
          (CubePathCond.append hS₁₂ h₃))
        (SwapReachable.trans (SwapReachable.pathSpanAtSortIso F _ (CubePathCond.append hS₁₂ h₃))
          (SwapReachable.congr (sortCube hSM (hML.trans hLT))
            (CubePathCond.append hS₁₂ h₃).sort hS₁₂₃))
  have hLHS : SwapReachable F h₁₂₃₁ hS₁₂₃ (Φ.inv ≫ (α_ (pSpan F L₁ h₁) (pSpan F L₂ h₂)
      (pSpan F L₃ h₃)).hom ≫ pSpan F L₁ h₁ ◁ (cubeCompIso F hSM hML).hom ≫
      (cubeCompIso F (hSM.trans hML) hLT).hom) := by
    have h_eq : Φ.inv ≫ (α_ (pSpan F L₁ h₁) (pSpan F L₂ h₂) (pSpan F L₃ h₃)).hom ≫ pSpan F L₁ h₁ ◁
        (appIso F L₂ L₃ h₂ h₃ h₂₃).hom ≫ (appIso F L₁ (L₂ ++ L₃) h₁ h₂₃ h₁₂₃₂).hom =
        eqToHom (pathSpanAt_congr (List.append_assoc L₁ L₂ L₃) h₁₂₃₁ h₁₂₃₂) := by
      dsimp only [Φ]; simp only [Iso.trans_inv, whiskerRightIso_inv, Category.assoc]
      rw [appIso_assoc F L₁ L₂ L₃ h₁ h₂ h₃ h₁₂ h₂₃ h₁₂₃₁ h₁₂₃₂,
        reassoc_of% (comp_whiskerRight A₁₂.inv A₁₂.hom _).symm, Iso.inv_hom_id, id_whiskerRight,
        Category.id_comp, Iso.inv_hom_id_assoc]
    dsimp only [cubeCompIso, cubeSpan]; simp only [Iso.trans_hom, eqToIso.hom, whiskerLeft_comp,
      Category.assoc]
    have hcomb := SwapReachable.trans
      (SwapReachable.congr (List.append_assoc L₁ L₂ L₃) h₁₂₃₁ h₁₂₃₂)
      (SwapReachable.trans
        (swIso_wl F L₁ h₁ (SwapReachable.trans (SwapReachable.pathSpanAtSortIso F _ h₂₃)
          (SwapReachable.congr (sortCube hSM hML) h₂₃.sort hS₂₃)) h₁₂₃₂
          (CubePathCond.append h₁ hS₂₃))
        (SwapReachable.trans (SwapReachable.pathSpanAtSortIso F _ (CubePathCond.append h₁ hS₂₃))
          (SwapReachable.congr (sortCube (hSM.trans hML) hLT)
            (CubePathCond.append h₁ hS₂₃).sort hS₁₂₃)))
    rw [← h_eq] at hcomb; dsimp only [L₁, L₂, L₃] at hcomb
    simpa only [whiskerLeft_comp, Category.assoc, Iso.hom_inv_id_assoc] using hcomb
  exact (cancel_epi Φ.inv).mp (SwapReachable.eq_of_isThreeCubeCoherent hF hLHS hRHS)

private lemma exists_erase_covBy {α : Type*} [DecidableEq α] {S T : Finset α} (h : S ⋖ T) :
    ∃ a ∈ T, T.erase a = S ∧ T \ S = {a} := by
  obtain ⟨a, haT, haS⟩ := Finset.exists_of_ssubset h.lt
  have hlt : S ⊂ insert a S := Finset.ssubset_insert haS
  have hins := (h.eq_or_eq hlt.le (Finset.insert_subset haT h.lt.le)).resolve_left hlt.ne.symm
  refine ⟨a, haT, by rw [← hins, Finset.erase_insert haS], ?_⟩
  rw [← hins]; ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨fun ⟨hx, hnx⟩ ↦ hx.elim id (absurd · hnx), fun hx ↦ ⟨Or.inl hx, hx ▸ haS⟩⟩

private lemma edgeCompNil {n : ℕ} (F : BCF n) {T M S : FS n} (hMS : M = S) (h₁ : M ⋖ T)
    (h₂ : S ⋖ T) (hP : PCond M S []) :
    F.edgeSpan h₁ ≫ pSpan F [] hP = F.edgeSpan h₂ ≫ 𝟙 (Obj F S) := by subst hMS; rw [pNil]

/-- On a covering edge `h : S ⋖ T`, `cubeSpan F h.le` is canonically `2`-isomorphic to
`F.edgeSpan h`. -/
def cubeSpanCovByIso {n : ℕ} (F : BurnsideCubeFunctor n) {S T : Finset (Fin n)} (h : S ⋖ T) :
    cubeSpan F h.le ≅ F.edgeSpan h :=
  let hEx := exists_erase_covBy h; let a := Classical.choose hEx
  have ha := Classical.choose_spec hEx
  have hs : (T \ S).sort (· ≤ ·) = [a] := by rw [ha.2.2]; exact Finset.sort_singleton (· ≤ ·) a
  have hP : PCond T S [a] := hs ▸ CubePathCond.cube h.le
  eqToIso (pathSpanAt_congr hs (CubePathCond.cube h.le) hP) ≪≫ eqToIso (pathSpanAt_cons hP) ≪≫
    eqToIso (edgeCompNil F ha.2.1 (ec ha.1) h hP.tail) ≪≫ ρ_ (F.edgeSpan h)

/-! ### 3. Path-Concatenation Inverse API -/

/-- `(pathAppendIso F L₁ L₂ ...).inv ≫ (cubeCompIso F hSM hMT).hom` is `SwapReachable`. -/
lemma SwapReachable.cubeCompIso_comp {n : ℕ} (F : BurnsideCubeFunctor n)
    {S M T : Finset (Fin n)} (hSM : S ⊆ M) (hMT : M ⊆ T) :
    SwapReachable F (CubePathCond.append (CubePathCond.cube hMT) (CubePathCond.cube hSM))
      (CubePathCond.cube (hSM.trans hMT))
      ((pathAppendIso F ((T \ M).sort (· ≤ ·)) ((M \ S).sort (· ≤ ·))
          (CubePathCond.cube hMT) (CubePathCond.cube hSM)
          (CubePathCond.append (CubePathCond.cube hMT) (CubePathCond.cube hSM))).inv ≫
        (cubeCompIso F hSM hMT).hom) := by
  dsimp only [cubeCompIso, cubeSpan]
  simp only [Iso.trans_hom, eqToIso.hom, Iso.inv_hom_id_assoc]
  exact SwapReachable.trans (SwapReachable.pathSpanAtSortIso F _ _)
    (SwapReachable.congr (sortCube hSM hMT) _ (CubePathCond.cube (hSM.trans hMT)))

/-- Left-congruence for `(pathAppendIso F L₁ L₂ ...).inv`. -/
lemma pathAppendIso_inv_congr_left {n : ℕ} (F : BurnsideCubeFunctor n) {T M S : Finset (Fin n)}
    {L₁ L₁' L₂ : List (Fin n)} (hL : L₁ = L₁') (h₁ : CubePathCond T M L₁)
    (h₁' : CubePathCond T M L₁') (h₂ : CubePathCond M S L₂)
    (h₁₂ : CubePathCond T S (L₁ ++ L₂)) (h₁'₂ : CubePathCond T S (L₁' ++ L₂)) :
    (pathAppendIso F L₁ L₂ h₁ h₂ h₁₂).inv =
      eqToHom (pathSpanAt_congr (by rw [hL]) h₁₂ h₁'₂) ≫
        (pathAppendIso F L₁' L₂ h₁' h₂ h₁'₂).inv ≫
        eqToHom (pathSpanAt_congr hL.symm h₁' h₁) ▷ pathSpanAt F L₂ h₂ := by
  subst hL; simp

private lemma appIso_sing_inv_rho_aux {C : Type*} [Bicategory C] {a b c : C} (e : a ⟶ b)
    {p₁ : b ⟶ b} (hp₁ : p₁ = 𝟙 b) {u : a ⟶ b} (hu : u = e ≫ p₁) (p₂ : b ⟶ c) {w : a ⟶ c}
    (hw : w = e ≫ p₂) : (consIso hu p₂ (unitIso hp₁ p₂) hw).inv ≫
      (eqToHom (by subst hp₁; exact hu) ≫ (ρ_ e).hom) ▷ p₂ = eqToHom hw := by
  subst hp₁ hu hw; simp only [consIso, unitIso, Iso.trans_inv, eqToIso.inv, whiskerLeftIso_inv,
    eqToHom_refl, Category.comp_id, Category.id_comp, Category.assoc]
  rw [← triangle, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id]

/-- Singleton evaluation for `(pathAppendIso F [a] L₂ ...).inv` composed with the right unitor. -/
lemma pathAppendIso_inv_singleton_rho {n : ℕ} (F : BurnsideCubeFunctor n)
    {T S : Finset (Fin n)} {a : Fin n} (haT : a ∈ T) {L₂ : List (Fin n)}
    (hP1 : CubePathCond T (T.erase a) [a]) (h₂ : CubePathCond (T.erase a) S L₂)
    (h12' : CubePathCond T S (a :: L₂)) :
    (pathAppendIso F [a] L₂ hP1 h₂ h12').inv ≫
        (eqToHom (by rw [pathSpanAt_cons hP1, pathSpanAt_nil hP1.tail]) ≫
          (ρ_ (F.edgeSpan (erase_covBy_of_mem haT))).hom) ▷ pathSpanAt F L₂ h₂ =
      eqToHom (pathSpanAt_cons h12') :=
  appIso_sing_inv_rho_aux (F.edgeSpan (erase_covBy_of_mem haT)) (pathSpanAt_nil hP1.tail)
    (pathSpanAt_cons hP1) (pathSpanAt F L₂ h₂) (pathSpanAt_cons h12')

private lemma consIso_comp_conj_aux {C : Type*} [Bicategory C] {a b c d : C} (e : a ⟶ b)
    {p₁ q₁ : b ⟶ c} {u₁ v₁ : a ⟶ c} (hu₁ : u₁ = e ≫ p₁) (hv₁ : v₁ = e ≫ q₁) (ι₁ : q₁ ≅ p₁)
    {p₂ q₂ : c ⟶ d} (ι₂ : q₂ ≅ p₂) {p₁₂ : b ⟶ d} (β : p₁ ≫ p₂ ≅ p₁₂) {w : a ⟶ d}
    (hw : w = e ≫ p₁₂) : (consIso hu₁ p₂ β hw).inv ≫
      (eqToHom hu₁ ≫ e ◁ ι₁.inv ≫ eqToHom hv₁.symm) ▷ p₂ ≫ v₁ ◁ ι₂.inv ≫
      eqToHom (congrArg (· ≫ q₂) hv₁) ≫ (α_ e q₁ q₂).hom =
      eqToHom hw ≫ e ◁ (β.inv ≫ ι₁.inv ▷ p₂ ≫ q₁ ◁ ι₂.inv) := by
  subst hu₁ hv₁ hw; simp only [consIso, Iso.trans_inv, eqToIso.inv, whiskerLeftIso_inv,
    eqToHom_refl, Category.comp_id, Category.id_comp, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% (associator_inv_naturality_middle e ι₁.inv p₂).symm,
    associator_naturality_right, Iso.inv_hom_id_assoc]

/-- Cons conjugation identity for `(pathAppendIso F (a :: L₁') L₂ ...).inv`. -/
lemma pathAppendIso_inv_cons_conj {n : ℕ} (F : BurnsideCubeFunctor n) {T M S : Finset (Fin n)}
    {a : Fin n} (haT : a ∈ T) {L₁' L₂ : List (Fin n)} (hP1 : CubePathCond T M (a :: L₁'))
    (h₂ : CubePathCond M S L₂) (h12a : CubePathCond T S (a :: (L₁' ++ L₂)))
    {q₁ : F.obj (OrderDual.toDual (T.erase a)) ⟶ F.obj (OrderDual.toDual M)}
    {v₁ : F.obj (OrderDual.toDual T) ⟶ F.obj (OrderDual.toDual M)}
    (hv₁ : v₁ = F.edgeSpan (erase_covBy_of_mem haT) ≫ q₁)
    (ι₁ : q₁ ≅ pathSpanAt F L₁' hP1.tail)
    {q₂ : F.obj (OrderDual.toDual M) ⟶ F.obj (OrderDual.toDual S)}
    (ι₂ : q₂ ≅ pathSpanAt F L₂ h₂) :
    (pathAppendIso F (a :: L₁') L₂ hP1 h₂ h12a).inv ≫
        (eqToHom (pathSpanAt_cons hP1) ≫ F.edgeSpan (erase_covBy_of_mem haT) ◁ ι₁.inv ≫
          eqToHom hv₁.symm) ▷ pathSpanAt F L₂ h₂ ≫
        v₁ ◁ ι₂.inv ≫ eqToHom (congrArg (· ≫ q₂) hv₁) ≫
        (α_ (F.edgeSpan (erase_covBy_of_mem haT)) q₁ q₂).hom =
      eqToHom (pathSpanAt_cons h12a) ≫
        F.edgeSpan (erase_covBy_of_mem haT) ◁
          ((pathAppendIso F L₁' L₂ hP1.tail h₂ h12a.tail).inv ≫
            ι₁.inv ▷ pathSpanAt F L₂ h₂ ≫ q₁ ◁ ι₂.inv) :=
  consIso_comp_conj_aux (F.edgeSpan (erase_covBy_of_mem haT)) (pathSpanAt_cons hP1) hv₁ ι₁ ι₂
    (pathAppendIso F L₁' L₂ hP1.tail h₂ h12a.tail) (pathSpanAt_cons h12a)

end PaperLib.KhovanovHomotopy

end
