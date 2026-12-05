module

public import PaperLib.Order.Lattice.SemilatticeSpectrum
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Opposites

/-!
# Categorical Duality for Meet-Semilattices with Top and Lower-Vietoris Representations

This module develops the categorical duality between meet-semilattices with top and $S$-spaces
via meet-relations following Celani and González (*A Categorical Duality for Semilattices and
Lattices*, Appl. Categor. Struct. 28 (2020), 853–875), together with one-to-one meet-relations and
Lower-Vietoris-type families following Calomino, Menchón, and Zuluaga Botero (*A Topological
Duality for Monotone Expansions of Semilattices*, Appl. Categor. Struct. 30 (2022), 1257–1282).
All results are proved under standard Lean axioms.
-/

public section

universe u v

namespace Order

section RelationsAndBox

/-- Relational fiber `R(x) = {y | (x, y) ∈ R}` of a binary relation `R : Set (X × Y)`. -/
@[expose] def relImage {X : Type*} {Y : Type*} (R : Set (X × Y)) (x : X) : Set Y :=
  {y | (x, y) ∈ R}

@[simp] lemma mem_relImage {X Y : Type*} {R : Set (X × Y)} {x : X} {y : Y} :
    y ∈ relImage R x ↔ (x, y) ∈ R := Iff.rfl

/-- Relational composition `T ∘ R = {(x, z) | ∃ y, (x, y) ∈ R ∧ (y, z) ∈ T}`. -/
@[expose] def relComp {X : Type*} {Y : Type*} {Z : Type*}
    (T : Set (Y × Z)) (R : Set (X × Y)) : Set (X × Z) :=
  {p | ∃ y, (p.1, y) ∈ R ∧ (y, p.2) ∈ T}

@[simp] lemma mem_relComp {X Y Z : Type*} {T : Set (Y × Z)} {R : Set (X × Y)} {p : X × Z} :
    p ∈ relComp T R ↔ ∃ y, (p.1, y) ∈ R ∧ (y, p.2) ∈ T := Iff.rfl

/-- Modal box operator `boxOp T U = {x | relImage T x ⊆ U}` associated to `T : Set (X × Y)`. -/
@[expose] def boxOp {X : Type*} {Y : Type*} (T : Set (X × Y)) (U : Set Y) : Set X :=
  {x | relImage T x ⊆ U}

@[simp] lemma mem_boxOp {X Y : Type*} {T : Set (X × Y)} {U : Set Y} {x : X} :
    x ∈ boxOp T U ↔ relImage T x ⊆ U := Iff.rfl

@[simp] lemma boxOp_univ {X Y : Type*} (T : Set (X × Y)) : boxOp T Set.univ = Set.univ := by
  ext x; simp

@[simp] lemma boxOp_inter {X Y : Type*} (T : Set (X × Y)) (U V : Set Y) :
    boxOp T (U ∩ V) = boxOp T U ∩ boxOp T V := by ext x; simp

/-- Monotonicity of `Order.boxOp` in its set argument. -/
theorem boxOp_mono {X Y : Type*} (T : Set (X × Y)) {U V : Set Y} (h : U ⊆ V) :
    boxOp T U ⊆ boxOp T V := fun _ hx ↦ hx.trans h

end RelationsAndBox

section MeetRelations

variable {X₁ X₂ X₃ X₄ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [TopologicalSpace X₃] [TopologicalSpace X₄]

/-- `T : Set (X₁ × X₂)` is a meet-relation from `S₁` to `S₂` if `boxOp T` maps `S(X₂)` into
`S(X₁)` and every fiber `relImage T x` is an intersection of members of `S(X₂)`. -/
@[expose] def IsMeetRelation (S₁ : SSpace X₁) (S₂ : SSpace X₂) (T : Set (X₁ × X₂)) : Prop :=
  (∀ ⦃U⦄, U ∈ subbasicCompls S₂.subbase → boxOp T U ∈ subbasicCompls S₁.subbase) ∧
    (∀ x : X₁, relImage T x = ⋂₀ {U ∈ subbasicCompls S₂.subbase | relImage T x ⊆ U})

/-- Definitional unfolding of `Order.IsMeetRelation`. -/
theorem isMeetRelation_def (S₁ : SSpace X₁) (S₂ : SSpace X₂) (T : Set (X₁ × X₂)) :
    IsMeetRelation S₁ S₂ T =
      ((∀ ⦃U⦄, U ∈ subbasicCompls S₂.subbase → boxOp T U ∈ subbasicCompls S₁.subbase) ∧
        (∀ x : X₁, relImage T x = ⋂₀ {U ∈ subbasicCompls S₂.subbase | relImage T x ⊆ U})) := rfl

@[simp] lemma isMeetRelation_iff {S₁ : SSpace X₁} {S₂ : SSpace X₂} {T : Set (X₁ × X₂)} :
    IsMeetRelation S₁ S₂ T ↔
      (∀ ⦃U⦄, U ∈ subbasicCompls S₂.subbase → boxOp T U ∈ subbasicCompls S₁.subbase) ∧
        (∀ x : X₁, relImage T x = ⋂₀ {U ∈ subbasicCompls S₂.subbase | relImage T x ⊆ U}) :=
  Iff.rfl

namespace IsMeetRelation
/-- Each fiber `relImage T x` of a meet-relation belongs to `subbasicCloseds S₂.subbase`. -/
theorem relImage_mem_subbasicCloseds {S₁ : SSpace X₁} {S₂ : SSpace X₂} {T : Set (X₁ × X₂)}
    (hT : IsMeetRelation S₁ S₂ T) (x : X₁) : relImage T x ∈ subbasicCloseds S₂.subbase :=
  ⟨{U ∈ subbasicCompls S₂.subbase | relImage T x ⊆ U}, fun _ hU ↦ hU.1, hT.2 x⟩

/-- Dual inf-top homomorphism `S₂.DualSemilattice → S₁.DualSemilattice` induced by `boxOp T`. -/
def boxHom {S₁ : SSpace X₁} {S₂ : SSpace X₂} {T : Set (X₁ × X₂)}
    (hT : IsMeetRelation S₁ S₂ T) : InfTopHom S₂.DualSemilattice S₁.DualSemilattice where
  toFun U := ⟨boxOp T U, hT.1 U.2⟩
  map_inf' _ _ := Subtype.ext (boxOp_inter T _ _)
  map_top' := Subtype.ext (boxOp_univ T)

@[simp] lemma coe_boxHom_apply {S₁ : SSpace X₁} {S₂ : SSpace X₂} {T : Set (X₁ × X₂)}
    (hT : IsMeetRelation S₁ S₂ T) (U : S₂.DualSemilattice) :
    ((hT.boxHom U : S₁.DualSemilattice) : Set X₁) = boxOp T U := by rfl

/-- A meet-relation is uniquely determined by its dual homomorphism `boxHom`. -/
theorem ext {S₁ : SSpace X₁} {S₂ : SSpace X₂} {T₁ T₂ : Set (X₁ × X₂)}
    (h₁ : IsMeetRelation S₁ S₂ T₁) (h₂ : IsMeetRelation S₁ S₂ T₂)
    (h : h₁.boxHom = h₂.boxHom) : T₁ = T₂ := by
  ext ⟨x, y⟩
  have hfib : ∀ z : X₁, relImage T₁ z = relImage T₂ z := fun z ↦ by
    rw [h₁.2 z, h₂.2 z]; congr 1; ext U
    refine ⟨fun ⟨hU, hsub⟩ ↦ ⟨hU, ?_⟩, fun ⟨hU, hsub⟩ ↦ ⟨hU, ?_⟩⟩
    · have hz : z ∈ h₁.boxHom ⟨U, hU⟩ := hsub; rw [h] at hz; exact hz
    · have hz : z ∈ h₂.boxHom ⟨U, hU⟩ := hsub; rw [← h] at hz; exact hz
  change y ∈ relImage T₁ x ↔ y ∈ relImage T₂ x; rw [hfib x]
end IsMeetRelation

/-- Dual meet-relation `R_f` associated to an inf-top homomorphism
`f : InfTopHom S₂.DualSemilattice S₁.DualSemilattice`. -/
@[expose] def meetRelOfHom (S₁ : SSpace X₁) (S₂ : SSpace X₂)
    (f : InfTopHom S₂.DualSemilattice S₁.DualSemilattice) : Set (X₁ × X₂) :=
  {p | ∀ U : S₂.DualSemilattice, p.1 ∈ f U → p.2 ∈ U}

private lemma boxOp_meetRelOfHom (S₁ : SSpace X₁) (S₂ : SSpace X₂)
    (f : InfTopHom S₂.DualSemilattice S₁.DualSemilattice) (U : S₂.DualSemilattice) :
    boxOp (meetRelOfHom S₁ S₂ f) U = (f U : Set X₁) := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx y hy ↦ hy U hx⟩
  let 𝒰 : {W : S₂.DualSemilattice // x ∈ f W} → Set X₂ := fun W ↦ (W.1 : Set X₂)ᶜ
  have hcov : (U : Set X₂)ᶜ ⊆ ⋃ W, 𝒰 W := fun y hyU ↦ by_contra fun hnot ↦ by
    simp only [Set.mem_iUnion, not_exists, 𝒰] at hnot
    exact hyU (hx fun W hxW ↦ by_contra fun hn ↦ hnot ⟨W, hxW⟩ hn)
  obtain ⟨t, ht⟩ := (S₂.isCompact_mem (mem_subbasicCompls_iff.mp U.2)).elim_finite_subcover 𝒰
    (fun W ↦ S₂.isOpen_of_mem_subbase (mem_subbasicCompls_iff.mp W.1.2)) hcov
  have hfin : x ∈ f (t.inf fun W ↦ W.1) := by
    classical
    clear hcov ht hx
    induction t using Finset.induction with
    | empty => simp only [Finset.inf_empty, map_top]; trivial
    | insert a s _ ih => rw [Finset.inf_insert, map_inf]; exact ⟨a.2, ih⟩
  have hle : t.inf (fun W ↦ W.1) ≤ U := fun y hy ↦ by_contra fun hyU ↦ by
    obtain ⟨W, hWt, hyW⟩ := Set.mem_iUnion₂.mp (ht hyU)
    exact hyW ((Finset.inf_le hWt : t.inf (fun W ↦ W.1) ≤ W.1) hy)
  have hinf : x ∈ f (t.inf fun W ↦ W.1) ⊓ f U := by
    rw [← map_inf, inf_eq_left.mpr hle]; exact hfin
  exact hinf.2

/-- For every `f : InfTopHom S₂.DualSemilattice S₁.DualSemilattice`, `meetRelOfHom S₁ S₂ f` is
a meet-relation. -/
theorem isMeetRelation_meetRelOfHom (S₁ : SSpace X₁) (S₂ : SSpace X₂)
    (f : InfTopHom S₂.DualSemilattice S₁.DualSemilattice) :
    IsMeetRelation S₁ S₂ (meetRelOfHom S₁ S₂ f) :=
  ⟨fun U hU ↦ (boxOp_meetRelOfHom S₁ S₂ f ⟨U, hU⟩).symm ▸ (f ⟨U, hU⟩).2, fun x ↦
    Set.Subset.antisymm (fun _ hy _ hU ↦ hU.2 hy) fun y hy U hxU ↦
      Set.mem_sInter.mp hy U ⟨U.2, by
        change x ∈ boxOp (meetRelOfHom S₁ S₂ f) U; rw [boxOp_meetRelOfHom]; exact hxU⟩⟩

@[simp] lemma boxHom_meetRelOfHom (S₁ : SSpace X₁) (S₂ : SSpace X₂)
    (f : InfTopHom S₂.DualSemilattice S₁.DualSemilattice) :
    (isMeetRelation_meetRelOfHom S₁ S₂ f).boxHom = f :=
  InfTopHom.ext fun U ↦ Subtype.ext (boxOp_meetRelOfHom S₁ S₂ f U)

@[simp] lemma meetRelOfHom_boxHom {S₁ : SSpace X₁} {S₂ : SSpace X₂} {T : Set (X₁ × X₂)}
    (hT : IsMeetRelation S₁ S₂ T) : meetRelOfHom S₁ S₂ hT.boxHom = T :=
  (isMeetRelation_meetRelOfHom S₁ S₂ hT.boxHom).ext hT (boxHom_meetRelOfHom S₁ S₂ hT.boxHom)

/-- Meet-relation composition `T * R`. -/
@[expose] def meetRelComp (S₃ : SSpace X₃) (T : Set (X₂ × X₃)) (R : Set (X₁ × X₂)) :
    Set (X₁ × X₃) :=
  {p | ∀ U ∈ subbasicCompls S₃.subbase, relImage (relComp T R) p.1 ⊆ U → p.2 ∈ U}

omit [TopologicalSpace X₁] [TopologicalSpace X₂] in
@[simp] lemma boxOp_meetRelComp (S₃ : SSpace X₃) (T : Set (X₂ × X₃)) (R : Set (X₁ × X₂))
    {U : Set X₃} (hU : U ∈ subbasicCompls S₃.subbase) :
    boxOp (meetRelComp S₃ T R) U = boxOp R (boxOp T U) := by
  ext x; refine ⟨fun hx y hy z hz ↦ hx ?_, fun hx z hz ↦ hz U hU fun _ ⟨_, hy, hw⟩ ↦ hx hy hw⟩
  exact fun _ _ hV ↦ hV ⟨y, hy, hz⟩

/-- Composition of two meet-relations is again a meet-relation. -/
theorem IsMeetRelation.comp {S₁ : SSpace X₁} {S₂ : SSpace X₂} {S₃ : SSpace X₃}
    {T : Set (X₂ × X₃)} {R : Set (X₁ × X₂)} (hT : IsMeetRelation S₂ S₃ T)
    (hR : IsMeetRelation S₁ S₂ R) : IsMeetRelation S₁ S₃ (meetRelComp S₃ T R) :=
  ⟨fun _ hU ↦ (boxOp_meetRelComp S₃ T R hU).symm ▸ hR.1 (hT.1 hU), fun _ ↦
    Set.Subset.antisymm (fun _ hy _ hU ↦ hU.2 hy) fun _ hz U hU hsub ↦
      Set.mem_sInter.mp hz U ⟨hU, fun _ hw ↦ hw U hU hsub⟩⟩

/-- `boxHom` sends meet-relation composition to contravariant homomorphism composition. -/
theorem boxHom_comp {S₁ : SSpace X₁} {S₂ : SSpace X₂} {S₃ : SSpace X₃}
    {T : Set (X₂ × X₃)} {R : Set (X₁ × X₂)} (hT : IsMeetRelation S₂ S₃ T)
    (hR : IsMeetRelation S₁ S₂ R) : (hT.comp hR).boxHom = hR.boxHom.comp hT.boxHom :=
  InfTopHom.ext fun U ↦ Subtype.ext (boxOp_meetRelComp S₃ T R U.2)

/-- Associativity of meet-relation composition `meetRelComp`. -/
theorem meetRelComp_assoc {S₁ : SSpace X₁} {S₂ : SSpace X₂} {S₃ : SSpace X₃} {S₄ : SSpace X₄}
    {W : Set (X₃ × X₄)} {T : Set (X₂ × X₃)} {R : Set (X₁ × X₂)} (hW : IsMeetRelation S₃ S₄ W)
    (hT : IsMeetRelation S₂ S₃ T) (hR : IsMeetRelation S₁ S₂ R) :
    meetRelComp S₄ W (meetRelComp S₃ T R) = meetRelComp S₄ (meetRelComp S₄ W T) R :=
  (hW.comp (hT.comp hR)).ext ((hW.comp hT).comp hR) <| by
    rw [boxHom_comp hW (hT.comp hR), boxHom_comp hT hR,
      boxHom_comp (hW.comp hT) hR, boxHom_comp hW hT]; rfl

/-- Identity meet-relation `Δ_X = {(x, y) | y ∈ closure {x}}` on a topological space `X`. -/
@[expose] def dualSpecRel (X : Type*) [TopologicalSpace X] : Set (X × X) :=
  {p | p.2 ∈ closure ({p.1} : Set X)}

/-- Subbasic characterization of `Order.dualSpecRel`. -/
theorem mem_dualSpecRel_iff_subbasicCompls (S : SSpace X₁) {p : X₁ × X₁} :
    p ∈ dualSpecRel X₁ ↔ ∀ U ∈ subbasicCompls S.subbase, p.1 ∈ U → p.2 ∈ U :=
  S.mem_closure_singleton_iff

/-- `boxOp (dualSpecRel X₁)` fixes every subbasic complement `U ∈ subbasicCompls S.subbase`. -/
theorem boxOp_dualSpecRel (S : SSpace X₁) {U : Set X₁} (hU : U ∈ subbasicCompls S.subbase) :
    boxOp (dualSpecRel X₁) U = U := by
  ext x; refine ⟨fun hx ↦ hx (subset_closure rfl), fun hx y hy ↦
    (mem_dualSpecRel_iff_subbasicCompls S).mp hy U hU hx⟩

/-- `dualSpecRel X₁` is a meet-relation from `S` to `S`. -/
theorem isMeetRelation_dualSpecRel (S : SSpace X₁) : IsMeetRelation S S (dualSpecRel X₁) :=
  ⟨fun _ hU ↦ (boxOp_dualSpecRel S hU).symm ▸ hU, fun x ↦
    Set.Subset.antisymm (fun _ hy _ hU ↦ hU.2 hy) fun _ hy ↦
      (mem_dualSpecRel_iff_subbasicCompls S).mpr fun U hU hxU ↦
        Set.mem_sInter.mp hy U ⟨hU, by
          change x ∈ boxOp (dualSpecRel X₁) U; rw [boxOp_dualSpecRel S hU]; exact hxU⟩⟩

@[simp] lemma boxHom_dualSpecRel (S : SSpace X₁) :
    (isMeetRelation_dualSpecRel S).boxHom = InfTopHom.id S.DualSemilattice :=
  InfTopHom.ext fun U ↦ Subtype.ext (boxOp_dualSpecRel S U.2)

/-- Left unit law for `dualSpecRel` under `meetRelComp`. -/
theorem dualSpecRel_meetRelComp {S₁ : SSpace X₁} {S₂ : SSpace X₂} {T : Set (X₁ × X₂)}
    (hT : IsMeetRelation S₁ S₂ T) : meetRelComp S₂ (dualSpecRel X₂) T = T :=
  ((isMeetRelation_dualSpecRel S₂).comp hT).ext hT <| by
    rw [boxHom_comp (isMeetRelation_dualSpecRel S₂) hT, boxHom_dualSpecRel S₂]; rfl

/-- Right unit law for `dualSpecRel` under `meetRelComp`. -/
theorem meetRelComp_dualSpecRel {S₁ : SSpace X₁} {S₂ : SSpace X₂} {T : Set (X₁ × X₂)}
    (hT : IsMeetRelation S₁ S₂ T) : meetRelComp S₂ T (dualSpecRel X₁) = T :=
  (hT.comp (isMeetRelation_dualSpecRel S₁)).ext hT <| by
    rw [boxHom_comp hT (isMeetRelation_dualSpecRel S₁), boxHom_dualSpecRel S₁]; rfl
end MeetRelations

section DualRelAndCounit
/-- Dual meet-relation `R_h = {(P, Q) | h ⁻¹' P ⊆ Q}` of an inf-top homomorphism `h`. -/
@[expose] def dualHomRel {A B : Type*} [SemilatticeInf A] [OrderTop A] [SemilatticeInf B]
    [OrderTop B] (h : InfTopHom A B) : Set (SemilatticeSpectrum B × SemilatticeSpectrum A) :=
  {p | h ⁻¹' (p.1 : Set B) ⊆ (p.2 : Set A)}

@[simp] lemma boxOp_dualHomRel_beta {A B : Type*} [SemilatticeInf A] [OrderTop A]
    [SemilatticeInf B] [OrderTop B] (h : InfTopHom A B) (a : A) :
    boxOp (dualHomRel h) (SemilatticeSpectrum.beta a) = SemilatticeSpectrum.beta (h a) := by
  ext P; refine ⟨fun hbox ↦ by_contra fun haP ↦ ?_, fun haP Q hPQ ↦ hPQ haP⟩
  let F : PFilter A := (IsPFilter.of_def (F := h ⁻¹' (P : Set B))
    ⟨⊤, by simp only [Set.mem_preimage, map_top, SetLike.mem_coe, SemilatticeSpectrum.top_mem]⟩
    (fun x hx y hy ↦ ⟨x ⊓ y, by
      simp only [Set.mem_preimage, map_inf, SetLike.mem_coe, SemilatticeSpectrum.inf_mem_iff]
      exact ⟨hx, hy⟩, inf_le_left, inf_le_right⟩)
    (fun {x y} hxy hx ↦ (P.inf_mem_iff.mp (by
      change h x ⊓ h y ∈ P; rw [← map_inf, inf_eq_left.mpr hxy]; exact hx)).2)).toPFilter
  obtain ⟨Q, hQ, hFQ, haQ⟩ := exists_infIrred_pfilter_notMem (F := F) (a := a) haP
  exact haQ (@hbox (SemilatticeSpectrum.mk Q hQ) hFQ)

/-- `dualHomRel h` is a meet-relation between the spectral $S$-spaces of `B` and `A`. -/
theorem isMeetRelation_dualHomRel {A B : Type*} [SemilatticeInf A] [OrderTop A]
    [SemilatticeInf B] [OrderTop B] (h : InfTopHom A B) :
    IsMeetRelation (SemilatticeSpectrum.dualSSpace B) (SemilatticeSpectrum.dualSSpace A)
      (dualHomRel h) := by
  simp only [isMeetRelation_iff, SemilatticeSpectrum.dualSSpace_subbase]
  refine ⟨fun _ hU ↦ ?_, fun P ↦ Set.Subset.antisymm (fun _ hy _ hV ↦ hV.2 hy) fun Q hQ a ha ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := SemilatticeSpectrum.mem_subbasicCompls_subbasicOpens_iff.mp hU
    rw [boxOp_dualHomRel_beta]; exact SemilatticeSpectrum.beta_mem_subbasicCompls (h a)
  · exact Set.mem_sInter.mp hQ (SemilatticeSpectrum.beta a)
      ⟨SemilatticeSpectrum.beta_mem_subbasicCompls a, fun _ hR ↦ hR ha⟩

/-- Functoriality on identities: `dualHomRel (InfTopHom.id A) = dualSpecRel _`. -/
theorem dualHomRel_id (A : Type*) [SemilatticeInf A] [OrderTop A] :
    dualHomRel (InfTopHom.id A) = dualSpecRel (SemilatticeSpectrum A) := by
  refine (isMeetRelation_dualHomRel (InfTopHom.id A)).ext
    (isMeetRelation_dualSpecRel (SemilatticeSpectrum.dualSSpace A))
    (InfTopHom.ext fun U ↦ Subtype.ext <| by
      rw [IsMeetRelation.coe_boxHom_apply, IsMeetRelation.coe_boxHom_apply,
        boxOp_dualSpecRel _ U.2, ← SemilatticeSpectrum.beta_betaInfTopSymmHom_apply A U,
        boxOp_dualHomRel_beta]; rfl)

/-- Functoriality on composition:
`dualHomRel (g.comp f) = meetRelComp _ (dualHomRel f) (dualHomRel g)`. -/
theorem dualHomRel_comp {A B C : Type*} [SemilatticeInf A] [OrderTop A] [SemilatticeInf B]
    [OrderTop B] [SemilatticeInf C] [OrderTop C] (g : InfTopHom B C) (f : InfTopHom A B) :
    dualHomRel (g.comp f) =
      meetRelComp (SemilatticeSpectrum.dualSSpace A) (dualHomRel f) (dualHomRel g) := by
  refine (isMeetRelation_dualHomRel (g.comp f)).ext
    ((isMeetRelation_dualHomRel f).comp (isMeetRelation_dualHomRel g))
    (InfTopHom.ext fun U ↦ Subtype.ext <| by
      rw [IsMeetRelation.coe_boxHom_apply, IsMeetRelation.coe_boxHom_apply,
        boxOp_meetRelComp _ _ _ U.2, ← SemilatticeSpectrum.beta_betaInfTopSymmHom_apply A U,
        boxOp_dualHomRel_beta, boxOp_dualHomRel_beta, boxOp_dualHomRel_beta]; rfl)

/-- Forward counit meet-relation `ε_X = {(P, x) | P ⊆ H_X(x)}`. -/
@[expose] def counitMeetRel {X : Type u} [TopologicalSpace X] (S : SSpace X) :
    Set (SemilatticeSpectrum S.DualSemilattice × X) :=
  {p | (p.1 : Set S.DualSemilattice) ⊆ S.evalPoint p.2}

/-- Inverse counit meet-relation `ε_X⁻¹ = {(x, P) | H_X(x) ⊆ P}`. -/
@[expose] def counitMeetRelInv {X : Type u} [TopologicalSpace X] (S : SSpace X) :
    Set (X × SemilatticeSpectrum S.DualSemilattice) :=
  {p | (S.evalPoint p.1 : Set S.DualSemilattice) ⊆ p.2}

@[simp] lemma boxOp_counitMeetRel {X : Type u} [TopologicalSpace X] (S : SSpace X)
    (U : S.DualSemilattice) : boxOp (counitMeetRel S) U = SemilatticeSpectrum.beta U := by
  ext P; refine ⟨fun h ↦ ?_, fun h x hx ↦ SetLike.mem_coe.mpr (S.mem_evalPoint_iff.mp (hx h))⟩
  obtain ⟨x, rfl⟩ := S.evalPoint_surjective P
  exact S.mem_evalPoint_iff.mpr (SetLike.mem_coe.mp (h Set.Subset.rfl))

@[simp] lemma boxOp_counitMeetRelInv {X : Type u} [TopologicalSpace X] (S : SSpace X)
    (U : S.DualSemilattice) : boxOp (counitMeetRelInv S) (SemilatticeSpectrum.beta U) = U := by
  ext x; exact ⟨fun h ↦ SetLike.mem_coe.mpr (S.mem_evalPoint_iff.mp (h Set.Subset.rfl)),
    fun hx P hP ↦ hP (S.mem_evalPoint_iff.mpr (SetLike.mem_coe.mp hx))⟩

/-- `counitMeetRel S` is a meet-relation from `dualSSpace S.DualSemilattice` to `S`. -/
theorem isMeetRelation_counitMeetRel {X : Type u} [TopologicalSpace X] (S : SSpace X) :
    IsMeetRelation (SemilatticeSpectrum.dualSSpace S.DualSemilattice) S (counitMeetRel S) := by
  rw [isMeetRelation_iff, SemilatticeSpectrum.dualSSpace_subbase]
  refine ⟨fun U hU ↦ (boxOp_counitMeetRel S ⟨U, hU⟩).symm ▸
      SemilatticeSpectrum.beta_mem_subbasicCompls _,
    fun P ↦ Set.Subset.antisymm (fun _ hy _ hV ↦ hV.2 hy) fun x hx U hU ↦
      S.mem_evalPoint_iff.mpr (SetLike.mem_coe.mp (Set.mem_sInter.mp hx U ⟨U.2, by
        change P ∈ boxOp (counitMeetRel S) U; rw [boxOp_counitMeetRel]; exact hU⟩))⟩

/-- `counitMeetRelInv S` is a meet-relation from `S` to `dualSSpace S.DualSemilattice`. -/
theorem isMeetRelation_counitMeetRelInv {X : Type u} [TopologicalSpace X] (S : SSpace X) :
    IsMeetRelation S (SemilatticeSpectrum.dualSSpace S.DualSemilattice) (counitMeetRelInv S) := by
  simp only [isMeetRelation_iff, SemilatticeSpectrum.dualSSpace_subbase]
  refine ⟨fun _ hU ↦ ?_, fun x ↦ Set.Subset.antisymm (fun _ hy _ hV ↦ hV.2 hy) fun P hP U hxU ↦ ?_⟩
  · obtain ⟨U, rfl⟩ := SemilatticeSpectrum.mem_subbasicCompls_subbasicOpens_iff.mp hU
    rw [boxOp_counitMeetRelInv]; exact U.2
  · exact Set.mem_sInter.mp hP (SemilatticeSpectrum.beta U)
      ⟨SemilatticeSpectrum.beta_mem_subbasicCompls U, fun _ hQ ↦ hQ hxU⟩

/-- `counitMeetRel S * counitMeetRelInv S = dualSpecRel X`. -/
theorem counitMeetRel_comp_inv {X : Type u} [TopologicalSpace X] (S : SSpace X) :
    meetRelComp S (counitMeetRel S) (counitMeetRelInv S) = dualSpecRel X :=
  ((isMeetRelation_counitMeetRel S).comp (isMeetRelation_counitMeetRelInv S)).ext
    (isMeetRelation_dualSpecRel S) (InfTopHom.ext fun U ↦ Subtype.ext <| by
      rw [IsMeetRelation.coe_boxHom_apply, boxOp_meetRelComp _ _ _ U.2, boxOp_counitMeetRel,
        boxOp_counitMeetRelInv, IsMeetRelation.coe_boxHom_apply, boxOp_dualSpecRel S U.2])

/-- `counitMeetRelInv S * counitMeetRel S = dualSpecRel (SemilatticeSpectrum S.DualSemilattice)`. -/
theorem counitMeetRelInv_comp {X : Type u} [TopologicalSpace X] (S : SSpace X) :
    meetRelComp (SemilatticeSpectrum.dualSSpace S.DualSemilattice) (counitMeetRelInv S)
      (counitMeetRel S) = dualSpecRel (SemilatticeSpectrum S.DualSemilattice) :=
  ((isMeetRelation_counitMeetRelInv S).comp (isMeetRelation_counitMeetRel S)).ext
    (isMeetRelation_dualSpecRel _) (InfTopHom.ext fun B ↦ Subtype.ext <| by
      rw [IsMeetRelation.coe_boxHom_apply, boxOp_meetRelComp _ _ _ B.2,
        IsMeetRelation.coe_boxHom_apply, boxOp_dualSpecRel _ B.2,
        ← SemilatticeSpectrum.beta_betaInfTopSymmHom_apply _ B,
        boxOp_counitMeetRelInv, boxOp_counitMeetRel])

/-- Meet-relation `T_h = {(x, y) | y ∈ closure {h x}}` associated to a map `h : X₁ → X₂`. -/
@[expose] def bijectiveMeetRel {X₁ : Type u} {X₂ : Type v} [TopologicalSpace X₂] (h : X₁ → X₂) :
    Set (X₁ × X₂) :=
  {p | p.2 ∈ closure ({h p.1} : Set X₂)}

/-- Action of `bijectiveMeetRel h` under `boxOp` on `subbasicCompls S₂.subbase`. -/
theorem boxOp_bijectiveMeetRel {X₁ : Type u} {X₂ : Type v} [TopologicalSpace X₂]
    (S₂ : SSpace X₂) (h : X₁ → X₂) {U : Set X₂} (hU : U ∈ subbasicCompls S₂.subbase) :
    boxOp (bijectiveMeetRel h) U = h ⁻¹' U := by
  ext x; refine ⟨fun hx ↦ hx (subset_closure rfl), fun hx y hy ↦
    (S₂.isClosed_of_mem_subbasicCompls hU).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr hx) hy⟩

private lemma preimage_mem_subbasicCompls_of_equiv {X₁ : Type u} {X₂ : Type v} [TopologicalSpace X₁]
    [TopologicalSpace X₂] {S₁ : SSpace X₁} {S₂ : SSpace X₂} (e : X₁ ≃ X₂)
    (hK : S₂.subbase = (fun V ↦ e '' V) '' S₁.subbase) {U : Set X₂} :
    e ⁻¹' U ∈ subbasicCompls S₁.subbase ↔ U ∈ subbasicCompls S₂.subbase := by
  rw [mem_subbasicCompls_iff, mem_subbasicCompls_iff, hK]
  refine ⟨fun hV ↦ ⟨e ⁻¹' Uᶜ, hV, Set.image_preimage_eq _ e.surjective⟩, fun ⟨V, hV, hVU⟩ ↦ ?_⟩
  rw [← Set.preimage_compl, ← hVU, Set.preimage_image_eq _ e.injective]; exact hV

private lemma subbase_symm_eq_of_equiv {X₁ : Type u} {X₂ : Type v} [TopologicalSpace X₁]
    [TopologicalSpace X₂] {S₁ : SSpace X₁} {S₂ : SSpace X₂} (e : X₁ ≃ X₂)
    (hK : S₂.subbase = (fun V ↦ e '' V) '' S₁.subbase) :
    S₁.subbase = (fun V ↦ e.symm '' V) '' S₂.subbase := by
  rw [hK]; ext V; refine ⟨fun hV ↦ ⟨e '' V, ⟨V, hV, rfl⟩, ?_⟩, fun ⟨W, ⟨V, hV, hW⟩, hWV⟩ ↦ ?_⟩
  · ext x; simp
  · rw [← hW] at hWV; convert hV using 1; ext x; simp [← hWV]

/-- A subbase-preserving bijection `e : X₁ ≃ X₂` induces a meet-relation `bijectiveMeetRel e`. -/
theorem isMeetRelation_bijectiveMeetRel {X₁ : Type u} {X₂ : Type v} [TopologicalSpace X₁]
    [TopologicalSpace X₂] (S₁ : SSpace X₁) (S₂ : SSpace X₂) (e : X₁ ≃ X₂)
    (hK : S₂.subbase = (fun V ↦ e '' V) '' S₁.subbase) :
    IsMeetRelation S₁ S₂ (bijectiveMeetRel e) :=
  ⟨fun _ hU ↦ (boxOp_bijectiveMeetRel S₂ e hU).symm ▸
    (preimage_mem_subbasicCompls_of_equiv e hK).mpr hU, fun x ↦
    Set.Subset.antisymm (fun _ hy _ hU ↦ hU.2 hy) fun y hy ↦
      (S₂.mem_closure_singleton_iff).mpr fun U hU hxU ↦
        Set.mem_sInter.mp hy U ⟨hU, by
          change x ∈ boxOp (bijectiveMeetRel e) U
          rw [boxOp_bijectiveMeetRel S₂ e hU]; exact hxU⟩⟩

/-- Composition `bijectiveMeetRel e.symm * bijectiveMeetRel e = dualSpecRel X₁`. -/
theorem bijectiveMeetRel_comp_symm {X₁ : Type u} {X₂ : Type v} [TopologicalSpace X₁]
    [TopologicalSpace X₂] (S₁ : SSpace X₁) (S₂ : SSpace X₂) (e : X₁ ≃ X₂)
    (hK : S₂.subbase = (fun V ↦ e '' V) '' S₁.subbase) :
    meetRelComp S₁ (bijectiveMeetRel e.symm) (bijectiveMeetRel e) = dualSpecRel X₁ := by
  have hK' := subbase_symm_eq_of_equiv e hK
  refine ((isMeetRelation_bijectiveMeetRel S₂ S₁ e.symm hK').comp
    (isMeetRelation_bijectiveMeetRel S₁ S₂ e hK)).ext (isMeetRelation_dualSpecRel S₁)
    (InfTopHom.ext fun U ↦ Subtype.ext ?_)
  rw [IsMeetRelation.coe_boxHom_apply, boxOp_meetRelComp _ _ _ U.2,
    boxOp_bijectiveMeetRel S₁ e.symm U.2,
    boxOp_bijectiveMeetRel S₂ e ((preimage_mem_subbasicCompls_of_equiv e.symm hK').mpr U.2),
    IsMeetRelation.coe_boxHom_apply, boxOp_dualSpecRel S₁ U.2]
  ext x; simp

/-- Composition `bijectiveMeetRel e * bijectiveMeetRel e.symm = dualSpecRel X₂`. -/
theorem symm_comp_bijectiveMeetRel {X₁ : Type u} {X₂ : Type v} [TopologicalSpace X₁]
    [TopologicalSpace X₂] (S₁ : SSpace X₁) (S₂ : SSpace X₂) (e : X₁ ≃ X₂)
    (hK : S₂.subbase = (fun V ↦ e '' V) '' S₁.subbase) :
    meetRelComp S₂ (bijectiveMeetRel e) (bijectiveMeetRel e.symm) = dualSpecRel X₂ :=
  bijectiveMeetRel_comp_symm S₂ S₁ e.symm (subbase_symm_eq_of_equiv e hK)

end DualRelAndCounit

section CategoriesAndDuality

open CategoryTheory

/-- Category `InfTopSemilatticeCat.{u}` of meet-semilattices with top and `InfTopHom`s. -/
structure InfTopSemilatticeCat : Type (u + 1) where
  /-- Underlying type of the meet-semilattice with top. -/
  carrier : Type u
  [semilatticeInf : SemilatticeInf carrier]
  [orderTop : OrderTop carrier]
attribute [instance] InfTopSemilatticeCat.semilatticeInf InfTopSemilatticeCat.orderTop

namespace InfTopSemilatticeCat
instance : CoeSort InfTopSemilatticeCat.{u} (Type u) := ⟨carrier⟩

/-- Wrap a `[SemilatticeInf A] [OrderTop A]` type into `Order.InfTopSemilatticeCat`. -/
@[expose] def of (A : Type u) [SemilatticeInf A] [OrderTop A] : InfTopSemilatticeCat.{u} := ⟨A⟩

instance instCategory : Category InfTopSemilatticeCat.{u} where
  Hom A B := InfTopHom A B
  id A := InfTopHom.id A
  comp f g := g.comp f

@[simp] lemma id_eq_id (A : InfTopSemilatticeCat.{u}) :
    (𝟙 A : InfTopHom A A) = InfTopHom.id A := rfl

@[simp] lemma comp_eq_comp {A B C : InfTopSemilatticeCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g : InfTopHom A C) = g.comp f := rfl

/-- Construct a categorical isomorphism in `Order.InfTopSemilatticeCat` from an `OrderIso`. -/
def isoOfOrderIso {A B : InfTopSemilatticeCat.{u}} (e : A ≃o B) : A ≅ B where
  hom := (e : InfTopHom A B)
  inv := (e.symm : InfTopHom B A)
  hom_inv_id := InfTopHom.ext fun a ↦ e.symm_apply_apply a
  inv_hom_id := InfTopHom.ext fun b ↦ e.apply_symm_apply b
end InfTopSemilatticeCat

/-- Category `SSpaceCat.{u}` of $S$-spaces and meet-relations. -/
structure SSpaceCat : Type (u + 1) where
  /-- Underlying topological space of the $S$-space. -/
  carrier : Type u
  [topologicalSpace : TopologicalSpace carrier]
  /-- Distinguished $S$-space structure on `carrier`. -/
  str : SSpace carrier
attribute [instance] SSpaceCat.topologicalSpace

namespace SSpaceCat
instance : CoeSort SSpaceCat.{u} (Type u) := ⟨carrier⟩

/-- Wrap an `Order.SSpace X` instance into `Order.SSpaceCat`. -/
@[expose] def of (X : Type u) [TopologicalSpace X] (S : SSpace X) : SSpaceCat.{u} := ⟨X, S⟩

instance instCategory : Category SSpaceCat.{u} where
  Hom X Y := {T : Set (X × Y) // IsMeetRelation X.str Y.str T}
  id X := ⟨dualSpecRel X, isMeetRelation_dualSpecRel X.str⟩
  comp R T := ⟨meetRelComp _ T.1 R.1, T.2.comp R.2⟩
  id_comp f := Subtype.ext (meetRelComp_dualSpecRel (f : {U : Set _ // IsMeetRelation _ _ U}).2)
  comp_id f := Subtype.ext (dualSpecRel_meetRelComp (f : {U : Set _ // IsMeetRelation _ _ U}).2)
  assoc R T W := Subtype.ext (meetRelComp_assoc
    (W : {U : Set _ // IsMeetRelation _ _ U}).2 (T : {U : Set _ // IsMeetRelation _ _ U}).2
    (R : {U : Set _ // IsMeetRelation _ _ U}).2)

/-- Underlying binary relation of a morphism in `Order.SSpaceCat`. -/
@[expose] def homRel {X Y : SSpaceCat.{u}} (R : X ⟶ Y) : Set (X × Y) :=
  (R : {T : Set (X × Y) // IsMeetRelation X.str Y.str T}).1

/-- Proof that a morphism in `Order.SSpaceCat` is a meet-relation. -/
theorem hom_isMeetRelation {X Y : SSpaceCat.{u}} (R : X ⟶ Y) :
    IsMeetRelation X.str Y.str (homRel R) :=
  (R : {T : Set (X × Y) // IsMeetRelation X.str Y.str T}).2

/-- Construct a morphism in `Order.SSpaceCat` from a meet-relation. -/
@[expose] def homMk {X Y : SSpaceCat.{u}} (T : Set (X × Y))
    (hT : IsMeetRelation X.str Y.str T) : X ⟶ Y :=
  show {R : Set (X × Y) // IsMeetRelation X.str Y.str R} from ⟨T, hT⟩

@[ext] lemma hom_ext {X Y : SSpaceCat.{u}} {R T : X ⟶ Y} (h : homRel R = homRel T) : R = T :=
  Subtype.ext h

@[simp] lemma id_rel (X : SSpaceCat.{u}) : homRel (𝟙 X) = dualSpecRel X := by rfl

@[simp] lemma comp_rel {X Y Z : SSpaceCat.{u}} (R : X ⟶ Y) (T : Y ⟶ Z) :
    homRel (R ≫ T) = meetRelComp Z.str (homRel T) (homRel R) := by rfl

@[simp] lemma homRel_homMk {X Y : SSpaceCat.{u}} (T : Set (X × Y))
    (hT : IsMeetRelation X.str Y.str T) : homRel (homMk T hT) = T := by rfl
end SSpaceCat

/-- Contravariant spectral functor `InfTopSemilatticeCat.{u}ᵒᵖ ⥤ SSpaceCat.{u}` sending `A` to
`SemilatticeSpectrum A` and `h` to `dualHomRel h`. -/
def InfTopSemilatticeCat.toSSpaceCat : InfTopSemilatticeCat.{u}ᵒᵖ ⥤ SSpaceCat.{u} where
  obj A := SSpaceCat.of (SemilatticeSpectrum A.unop) (SemilatticeSpectrum.dualSSpace A.unop)
  map h := SSpaceCat.homMk (dualHomRel h.unop) (isMeetRelation_dualHomRel h.unop)
  map_id A := SSpaceCat.hom_ext (by
    rw [SSpaceCat.id_rel]; dsimp only [SSpaceCat.homRel, SSpaceCat.homMk]
    rw [CategoryTheory.unop_id, InfTopSemilatticeCat.id_eq_id, dualHomRel_id]; rfl)
  map_comp f g := SSpaceCat.hom_ext (by
    rw [SSpaceCat.comp_rel]; dsimp only [SSpaceCat.homRel, SSpaceCat.homMk]
    rw [CategoryTheory.unop_comp, InfTopSemilatticeCat.comp_eq_comp, dualHomRel_comp]; rfl)

/-- Contravariant functor `SSpaceCat.{u} ⥤ InfTopSemilatticeCat.{u}ᵒᵖ` sending `X` to
`X.str.DualSemilattice` and `T` to `boxHom T`. -/
def SSpaceCat.toInfTopSemilatticeCat : SSpaceCat.{u} ⥤ InfTopSemilatticeCat.{u}ᵒᵖ where
  obj X := Opposite.op (InfTopSemilatticeCat.of X.str.DualSemilattice)
  map T := Quiver.Hom.op (SSpaceCat.hom_isMeetRelation T).boxHom
  map_id X := Quiver.Hom.unop_inj (InfTopHom.ext fun U ↦ Subtype.ext <| by
    dsimp only [Opposite.unop_op, InfTopSemilatticeCat.of] at U ⊢
    rw [CategoryTheory.unop_id, InfTopSemilatticeCat.id_eq_id]
    exact boxOp_dualSpecRel X.str U.2)
  map_comp R T := Quiver.Hom.unop_inj (InfTopHom.ext fun U ↦ Subtype.ext <| by
    dsimp only [Opposite.unop_op, InfTopSemilatticeCat.of] at U ⊢
    rw [CategoryTheory.unop_comp, InfTopSemilatticeCat.comp_eq_comp]
    exact boxOp_meetRelComp _ _ _ U.2)

/-- Unit natural isomorphism `𝟭 InfTopSemilatticeCatᵒᵖ ≅ toSSpaceCat ⋙ toInfTopSemilatticeCat`
induced by `betaOrderIso`. -/
noncomputable def semilatticeDualityUnit :
    𝟭 InfTopSemilatticeCat.{u}ᵒᵖ ≅
      InfTopSemilatticeCat.toSSpaceCat.{u} ⋙ SSpaceCat.toInfTopSemilatticeCat.{u} :=
  NatIso.ofComponents
    (fun A ↦
      (InfTopSemilatticeCat.isoOfOrderIso (SemilatticeSpectrum.betaOrderIso A.unop)).op.symm)
    fun {A B} h ↦ Quiver.Hom.unop_inj (InfTopHom.ext fun U ↦ by
      dsimp only [Functor.comp_obj, Functor.id_obj, InfTopSemilatticeCat.toSSpaceCat,
        SSpaceCat.toInfTopSemilatticeCat, InfTopSemilatticeCat.of, SSpaceCat.of] at U ⊢
      let f : InfTopHom B.unop A.unop := h.unop
      apply SemilatticeSpectrum.beta_injective
      change SemilatticeSpectrum.beta (f ((SemilatticeSpectrum.betaOrderIso B.unop).symm U)) =
        SemilatticeSpectrum.beta
          ((SemilatticeSpectrum.betaOrderIso A.unop).symm
            ((isMeetRelation_dualHomRel f).boxHom U))
      rw [SemilatticeSpectrum.beta_betaOrderIso_symm, IsMeetRelation.coe_boxHom_apply,
        ← SemilatticeSpectrum.beta_betaOrderIso_symm B.unop U, boxOp_dualHomRel_beta])

/-- Counit natural isomorphism `toInfTopSemilatticeCat ⋙ toSSpaceCat ≅ 𝟭 SSpaceCat` induced by
`counitMeetRel`. -/
def semilatticeDualityCounit :
    SSpaceCat.toInfTopSemilatticeCat.{u} ⋙ InfTopSemilatticeCat.toSSpaceCat.{u} ≅
      𝟭 SSpaceCat.{u} :=
  NatIso.ofComponents
    (fun X ↦
      { hom := SSpaceCat.homMk (counitMeetRel X.str) (isMeetRelation_counitMeetRel X.str)
        inv := SSpaceCat.homMk (counitMeetRelInv X.str)
          (isMeetRelation_counitMeetRelInv X.str)
        hom_inv_id := SSpaceCat.hom_ext (by
          rw [SSpaceCat.comp_rel, SSpaceCat.id_rel]; dsimp only [SSpaceCat.homRel, SSpaceCat.homMk]
          exact counitMeetRelInv_comp X.str)
        inv_hom_id := SSpaceCat.hom_ext (by
          rw [SSpaceCat.comp_rel, SSpaceCat.id_rel]; dsimp only [SSpaceCat.homRel, SSpaceCat.homMk]
          exact counitMeetRel_comp_inv X.str) })
    fun {X Y} T ↦ SSpaceCat.hom_ext (by
      dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
        InfTopSemilatticeCat.toSSpaceCat, SSpaceCat.toInfTopSemilatticeCat,
        InfTopSemilatticeCat.of, SSpaceCat.of]
      rw [SSpaceCat.comp_rel, SSpaceCat.comp_rel, SSpaceCat.homRel_homMk,
        SSpaceCat.homRel_homMk, SSpaceCat.homRel_homMk]
      exact ((isMeetRelation_counitMeetRel Y.str).comp
        (isMeetRelation_dualHomRel (SSpaceCat.hom_isMeetRelation T).boxHom)).ext
        ((SSpaceCat.hom_isMeetRelation T).comp (isMeetRelation_counitMeetRel X.str))
        (InfTopHom.ext fun U ↦ Subtype.ext <| by
          rw [IsMeetRelation.coe_boxHom_apply, IsMeetRelation.coe_boxHom_apply,
            boxOp_meetRelComp _ _ _ U.2, boxOp_meetRelComp _ _ _ U.2, boxOp_counitMeetRel,
            boxOp_dualHomRel_beta,
            ← IsMeetRelation.coe_boxHom_apply (SSpaceCat.hom_isMeetRelation T) U,
            boxOp_counitMeetRel]))

/-- Categorical dual equivalence `InfTopSemilatticeCat.{u}ᵒᵖ ≌ SSpaceCat.{u}`
(Celani–González). -/
noncomputable def semilatticeDuality : InfTopSemilatticeCat.{u}ᵒᵖ ≌ SSpaceCat.{u} :=
  CategoryTheory.Equivalence.mk InfTopSemilatticeCat.toSSpaceCat
    SSpaceCat.toInfTopSemilatticeCat semilatticeDualityUnit semilatticeDualityCounit

end CategoriesAndDuality

section OneToOneAndVietoris

variable {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]

/-- A meet-relation `T` from `S₁` to `S₂` is one-to-one if for every `x ∉ U` with `U ∈ S(X₁)`
there exists `V ∈ S(X₂)` separating `x` from `U` via `boxOp T V`. -/
@[expose] def IsOneToOneMeetRelation (S₁ : SSpace X₁) (S₂ : SSpace X₂) (T : Set (X₁ × X₂)) :
    Prop :=
  IsMeetRelation S₁ S₂ T ∧ ∀ x : X₁, ∀ U ∈ subbasicCompls S₁.subbase, x ∉ U →
    ∃ V ∈ subbasicCompls S₂.subbase, U ⊆ boxOp T V ∧ x ∉ boxOp T V

/-- Definitional unfolding of `Order.IsOneToOneMeetRelation`. -/
theorem isOneToOneMeetRelation_def (S₁ : SSpace X₁) (S₂ : SSpace X₂) (T : Set (X₁ × X₂)) :
    IsOneToOneMeetRelation S₁ S₂ T =
      (IsMeetRelation S₁ S₂ T ∧ ∀ x : X₁, ∀ U ∈ subbasicCompls S₁.subbase, x ∉ U →
        ∃ V ∈ subbasicCompls S₂.subbase, U ⊆ boxOp T V ∧ x ∉ boxOp T V) := rfl

@[simp] lemma isOneToOneMeetRelation_iff {S₁ : SSpace X₁} {S₂ : SSpace X₂} {T : Set (X₁ × X₂)} :
    IsOneToOneMeetRelation S₁ S₂ T ↔
      IsMeetRelation S₁ S₂ T ∧ ∀ x : X₁, ∀ U ∈ subbasicCompls S₁.subbase, x ∉ U →
        ∃ V ∈ subbasicCompls S₂.subbase, U ⊆ boxOp T V ∧ x ∉ boxOp T V := Iff.rfl

/-- Surjectivity of `hT.boxHom` is equivalent to `T` being a one-to-one meet-relation. -/
theorem boxHom_surjective_iff_isOneToOneMeetRelation {S₁ : SSpace X₁} {S₂ : SSpace X₂}
    {T : Set (X₁ × X₂)} (hT : IsMeetRelation S₁ S₂ T) :
    Function.Surjective hT.boxHom ↔ IsOneToOneMeetRelation S₁ S₂ T := by
  refine ⟨fun hsurj ↦ ⟨hT, fun x U hU hxU ↦ ?_⟩, fun h11 U ↦ ?_⟩
  · obtain ⟨V, hV⟩ := hsurj ⟨U, hU⟩
    exact ⟨V.1, V.2, by rw [← hT.coe_boxHom_apply V, hV],
      by rw [← hT.coe_boxHom_apply V, hV]; exact hxU⟩
  · let 𝒰 : {V : S₂.DualSemilattice // (U : Set X₁) ⊆ boxOp T V} → Set X₁ :=
      fun V ↦ (boxOp T V.1)ᶜ
    have hcov : (U : Set X₁)ᶜ ⊆ ⋃ V, 𝒰 V := fun x hxU ↦ by
      obtain ⟨V, hV, hUV, hxV⟩ := h11.2 x U.1 U.2 hxU
      exact Set.mem_iUnion.mpr ⟨⟨⟨V, hV⟩, hUV⟩, hxV⟩
    obtain ⟨t, ht⟩ := (S₁.isCompact_mem (mem_subbasicCompls_iff.mp U.2)).elim_finite_subcover 𝒰
      (fun V ↦ S₁.isOpen_of_mem_subbase (mem_subbasicCompls_iff.mp (hT.1 V.1.2))) hcov
    let W : S₂.DualSemilattice := t.inf fun V ↦ V.1
    refine ⟨W, Subtype.ext (Set.Subset.antisymm (fun x hx ↦ by_contra fun hxU ↦ ?_)
      (fun x hx y hy ↦ ?_))⟩
    · obtain ⟨V, hVt, hxV⟩ := Set.mem_iUnion₂.mp (ht hxU)
      exact hxV (fun z hz ↦ (Finset.inf_le hVt : W ≤ V.1) (hx hz))
    · have hWsub : (W : Set X₂) = ⋂ V ∈ t, (V.1 : Set X₂) := by
        clear ht hcov hx hy
        induction t using Finset.induction with
        | empty => simp [W]
        | insert a s _ ih => ext z; simp [W, Finset.inf_insert, ← ih]
      rw [hWsub, Set.mem_iInter₂]
      exact fun V hVt ↦ V.2 hx hy

/-- An inf-top homomorphism `h` is surjective if and only if `dualHomRel h` is one-to-one. -/
theorem surjective_iff_isOneToOneMeetRelation_dualHomRel {A B : Type*} [SemilatticeInf A]
    [OrderTop A] [SemilatticeInf B] [OrderTop B] (h : InfTopHom A B) :
    Function.Surjective h ↔
      IsOneToOneMeetRelation (SemilatticeSpectrum.dualSSpace B) (SemilatticeSpectrum.dualSSpace A)
        (dualHomRel h) := by
  rw [← boxHom_surjective_iff_isOneToOneMeetRelation (isMeetRelation_dualHomRel h)]
  have hcomp : (isMeetRelation_dualHomRel h).boxHom =
      (SemilatticeSpectrum.betaInfTopHom B).comp
        (h.comp (SemilatticeSpectrum.betaInfTopSymmHom A)) :=
    InfTopHom.ext fun U ↦ Subtype.ext <| by
      rw [IsMeetRelation.coe_boxHom_apply, ← SemilatticeSpectrum.beta_betaInfTopSymmHom_apply A U,
        boxOp_dualHomRel_beta]; simp
  rw [hcomp]
  refine ⟨fun hsurj U ↦ ?_, fun hsurj b ↦ ?_⟩
  · obtain ⟨a, ha⟩ := hsurj (SemilatticeSpectrum.betaInfTopSymmHom B U)
    exact ⟨SemilatticeSpectrum.betaInfTopHom A a, by simp [ha]⟩
  · obtain ⟨U, hU⟩ := hsurj (SemilatticeSpectrum.betaInfTopHom B b)
    exact ⟨SemilatticeSpectrum.betaInfTopSymmHom A U,
      (SemilatticeSpectrum.betaOrderIso B).injective
        (Subtype.ext (by simpa using congrArg Subtype.val hU))⟩

/-- Every one-to-one meet-relation has nonempty fibers `relImage T x`. -/
theorem relImage_nonempty_of_isOneToOneMeetRelation {S₁ : SSpace X₁} {S₂ : SSpace X₂}
    {T : Set (X₁ × X₂)} (hT : IsOneToOneMeetRelation S₁ S₂ T) (x : X₁) :
    (relImage T x).Nonempty := by
  obtain ⟨W, hW, hxW⟩ : x ∈ ⋃₀ S₁.subbase := S₁.sUnion_subbase ▸ trivial
  obtain ⟨V, _, _, hxV⟩ := hT.2 x Wᶜ (compl_mem_subbasicCompls_iff.mpr hW) (not_not.mpr hxW)
  exact Set.not_subset.mp hxV |> fun ⟨y, hy, _⟩ ↦ ⟨y, hy⟩

/-- Underlying type `↥F` of a Lower-Vietoris family `F : Set (Set X)`. -/
@[expose] def LowerVietoris {X : Type u} (_K : Set (Set X)) (F : Set (Set X)) : Type u := ↥F

namespace LowerVietoris
instance {X : Type u} {K : Set (Set X)} {F : Set (Set X)} :
    CoeOut (LowerVietoris K F) (Set X) := ⟨Subtype.val⟩

@[ext] lemma ext {X : Type u} {K : Set (Set X)} {F : Set (Set X)}
    {Y Z : LowerVietoris K F} (h : Y.1 = Z.1) : Y = Z := Subtype.ext h
end LowerVietoris

/-- Lower-Vietoris hit set `◇_F(U) = {Y ∈ F | (Y ∩ U).Nonempty}`. -/
@[expose] def vietorisHit {X : Type u} (K : Set (Set X)) (F : Set (Set X)) (U : Set X) :
    Set (LowerVietoris K F) := {Y | (Y.1 ∩ U).Nonempty}

/-- Lower-Vietoris subbase `K_F = {◇_F(U) | U ∈ K}`. -/
@[expose] def vietorisSubbase {X : Type u} (K : Set (Set X)) (F : Set (Set X)) :
    Set (Set (LowerVietoris K F)) := {V | ∃ U ∈ K, V = vietorisHit K F U}

instance LowerVietoris.instTopologicalSpace {X : Type u} (K : Set (Set X)) (F : Set (Set X)) :
    TopologicalSpace (LowerVietoris K F) := TopologicalSpace.generateFrom (vietorisSubbase K F)

/-- Predicate asserting that a subbase `M` on `[TopologicalSpace Y]` arises from an `SSpace Y`. -/
@[expose] def IsSSpaceSubbase {Y : Type u} [TopologicalSpace Y] (M : Set (Set Y)) : Prop :=
  Nonempty {S_Y : SSpace Y // S_Y.subbase = M}

/-- Extract an `Order.SSpace Y` witness from `Order.IsSSpaceSubbase M`. -/
noncomputable def IsSSpaceSubbase.toSSpace {Y : Type u} [TopologicalSpace Y] {M : Set (Set Y)}
    (hM : IsSSpaceSubbase M) : SSpace Y := (Classical.choice hM).1

@[simp] lemma IsSSpaceSubbase.toSSpace_subbase {Y : Type u} [TopologicalSpace Y] {M : Set (Set Y)}
    (hM : IsSSpaceSubbase M) : hM.toSSpace.subbase = M := (Classical.choice hM).2

/-- A family `F ⊆ subbasicCloseds S.subbase` of nonempty sets is a Lower-Vietoris-type family if
`vietorisSubbase S.subbase F` defines an $S$-space structure on `LowerVietoris S.subbase F`. -/
@[expose] def IsLowerVietorisFamily {X : Type u} [TopologicalSpace X] (S : SSpace X)
    (F : Set (Set X)) : Prop :=
  (∀ Y ∈ F, Y ∈ subbasicCloseds S.subbase ∧ Y.Nonempty) ∧
    IsSSpaceSubbase (vietorisSubbase S.subbase F)

/-- Canonical evaluation relation `T_F = {(Y, x) ∈ F × X | x ∈ Y}`. -/
@[expose] def vietorisCanonRel {X : Type u} (K : Set (Set X)) (F : Set (Set X)) :
    Set (LowerVietoris K F × X) := {p | p.2 ∈ p.1.1}

/-- For any Lower-Vietoris-type family `F`, `vietorisCanonRel S.subbase F` is a one-to-one
meet-relation. -/
theorem isOneToOneMeetRelation_vietorisCanonRel {X : Type u} [TopologicalSpace X] {S : SSpace X}
    {F : Set (Set X)} (hF : IsLowerVietorisFamily S F) :
    IsOneToOneMeetRelation hF.2.toSSpace S (vietorisCanonRel S.subbase F) := by
  have hbox : ∀ A : Set X,
      boxOp (vietorisCanonRel S.subbase F) A = (vietorisHit S.subbase F Aᶜ)ᶜ := fun A ↦ by
    ext Y
    simp only [mem_boxOp, Set.mem_compl_iff, vietorisHit, Set.mem_ofPred_eq,
      Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff]
    exact ⟨fun h x hx ↦ hx.2 (h hx.1), fun h x hx ↦ by_contra fun hxA ↦ h x ⟨hx, hxA⟩⟩
  refine ⟨⟨fun U hU ↦ ?_, fun Y ↦ ?_⟩, fun Y B hB hYB ↦ ?_⟩
  · rw [hbox U, mem_subbasicCompls_iff, compl_compl, hF.2.toSSpace_subbase]
    exact ⟨Uᶜ, mem_subbasicCompls_iff.mp hU, rfl⟩
  · obtain ⟨𝒜, h𝒜, hY⟩ := (hF.1 Y.1 Y.2).1
    refine Set.Subset.antisymm (fun _ hx _ hU ↦ hU.2 hx) fun x hx ↦ ?_
    change x ∈ Y.1; rw [hY, Set.mem_sInter]
    exact fun A hA ↦ Set.mem_sInter.mp hx A ⟨h𝒜 hA, fun _ hz ↦
      Set.sInter_subset_of_mem hA (hY ▸ hz)⟩
  · rw [mem_subbasicCompls_iff, hF.2.toSSpace_subbase] at hB
    obtain ⟨U, hU, hUB⟩ := hB
    have hB_eq : B = boxOp (vietorisCanonRel S.subbase F) Uᶜ := by
      rw [hbox Uᶜ, compl_compl, ← hUB, compl_compl]
    exact ⟨Uᶜ, compl_mem_subbasicCompls_iff.mpr hU, hB_eq ▸ Set.Subset.rfl, hB_eq ▸ hYB⟩

/-- Non-vacuity witness: in any $S$-space `(X, S)`, the family `{closure {x} | x : X}` is a
Lower-Vietoris-type family. -/
theorem isLowerVietorisFamily_closureSingleton {X : Type u} [TopologicalSpace X] (S : SSpace X) :
    IsLowerVietorisFamily S {Y | ∃ x : X, Y = closure ({x} : Set X)} := by
  let F : Set (Set X) := {Y | ∃ x : X, Y = closure ({x} : Set X)}
  refine ⟨fun Y ⟨x, hx⟩ ↦ ⟨⟨{A ∈ subbasicCompls S.subbase | x ∈ A}, fun _ h ↦ h.1, ?_⟩,
    hx ▸ ⟨x, subset_closure rfl⟩⟩, ?_⟩
  · subst hx; ext y; simp only [Set.mem_sInter, Set.mem_ofPred_eq, and_imp]
    exact S.mem_closure_singleton_iff
  · let h : X → LowerVietoris S.subbase F := fun x ↦ ⟨closure ({x} : Set X), x, rfl⟩
    have h_le : ∀ {a b : X}, closure ({a} : Set X) = closure ({b} : Set X) →
        ∀ A : S.DualSemilattice, a ∈ A → b ∈ A := fun hcl A ha ↦
      (S.mem_closure_singleton_iff.mp (hcl ▸ subset_closure rfl)) A.1 A.2 ha
    have hh : Function.Bijective h := ⟨fun x y hxy ↦ S.evalPoint_injective (by
      have hcl : closure ({x} : Set X) = closure ({y} : Set X) := congrArg Subtype.val hxy
      ext A; simp only [S.mem_evalPoint_iff]
      exact ⟨h_le hcl A, h_le hcl.symm A⟩), fun ⟨Y, x, hx⟩ ↦ ⟨x, by ext; simp [h, hx]⟩⟩
    have himg : ∀ U ∈ S.subbase, h '' U = vietorisHit S.subbase F U := fun U hU ↦ by
      ext ⟨Y, x, rfl⟩
      refine ⟨fun ⟨x', hx', hx'eq⟩ ↦ ⟨x, subset_closure rfl, (hh.injective hx'eq) ▸ hx'⟩,
        fun ⟨y, hyc, hyU⟩ ↦ ?_⟩
      obtain ⟨z, hzU, hzx⟩ := mem_closure_iff.mp hyc U (S.isOpen_of_mem_subbase hU) hyU
      exact ⟨x, hzx ▸ hzU, rfl⟩
    have hK : vietorisSubbase S.subbase F = (fun V ↦ h '' V) '' S.subbase := by
      ext W; refine ⟨fun ⟨U, hU, hUW⟩ ↦ ⟨U, hU, ?_⟩, fun ⟨U, hU, hUW⟩ ↦ ⟨U, hU, ?_⟩⟩
      · rw [hUW]; exact himg U hU
      · rw [← hUW]; exact himg U hU
    exact ⟨⟨SSpace.ofBijective S h hh (vietorisSubbase S.subbase F) rfl hK,
      SSpace.ofBijective_subbase S h hh (vietorisSubbase S.subbase F) rfl hK⟩⟩

end OneToOneAndVietoris

end Order
