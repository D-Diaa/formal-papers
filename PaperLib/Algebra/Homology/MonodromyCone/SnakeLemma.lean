module

public import PaperLib.Algebra.Homology.MonodromyCone.Extension

/-!
# Equivariant Snake Connecting Map and `3 × 3` Open-Closed Support Isomorphism

Equivariant snake connecting homomorphisms for short exact sequences of `R`-modules with commuting
endomorphisms, together with the `3 × 3` open-closed support snake isomorphism:

- **Equivariant snake connecting map**: `LinearMap.kerMap`, `LinearMap.cokerMap`,
  `LinearMap.snakeConnecting : ker D_Q →ₗ[R] A ⧸ range D_A`, characterized elementwise by
  `LinearMap.snakeConnecting_apply_of_eq`, exactness at both ends
  (`LinearMap.exact_kerMap_snakeConnecting`, `LinearMap.exact_snakeConnecting_cokerMap`),
  functorial naturality (`LinearMap.snakeConnecting_naturality`), pullback and pushout naturality
  (`LinearMap.pullbackExtEndo`, `LinearMap.snakeConnecting_pullback`, `LinearMap.pushoutExtEndo`,
  `LinearMap.snakeConnecting_pushout`), sign negation under `i ↦ -i`
  (`LinearMap.snakeConnecting_neg_incl`), and the derived-category TR2 convention
  `LinearMap.derivedConnecting := -LinearMap.snakeConnecting`.
- **`3 × 3` open-closed support snake isomorphism**: `LinearMap.openClosedSnakeEquiv` giving a
  canonical equivalence `ker h_C ≃ₗ[R] A₂ ⧸ range h_A` for two short exact sequences sharing the
  middle module `B`, together with endomorphism equivariance
  (`LinearMap.openClosedSnakeEquiv_equivariant`).

## Main declarations

* `LinearMap.kerMap`, `LinearMap.cokerMap`, `LinearMap.snakeConnecting`,
  `LinearMap.snakeConnecting_apply_of_eq`, `LinearMap.exact_kerMap_snakeConnecting`,
  `LinearMap.exact_snakeConnecting_cokerMap`, `LinearMap.snakeConnecting_naturality`,
  `LinearMap.pullbackExtEndo`, `LinearMap.snakeConnecting_pullback`,
  `LinearMap.pushoutExtEndo`, `LinearMap.snakeConnecting_pushout`,
  `LinearMap.snakeConnecting_neg_incl`, `LinearMap.derivedConnecting`,
  `LinearMap.derivedConnecting_apply`.
* `LinearMap.openClosedSnake_injective`, `LinearMap.openClosedSnake_surjective`,
  `LinearMap.openClosedSnakeEquiv`, `LinearMap.openClosedSnakeEquiv_apply_of_eq`,
  `LinearMap.cokerMapEndo`, `LinearMap.openClosedSnakeEquiv_equivariant`.
-/

@[expose] public section

namespace LinearMap

section EquivariantSnake

variable {R : Type*} [Ring R]

section KerCokerMaps

variable {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Induced map `ker DM →ₗ[R] ker DN` from an equivariant map `f : M →ₗ[R] N`. -/
def kerMap (f : M →ₗ[R] N) {DM : Module.End R M} {DN : Module.End R N}
    (hf : DN ∘ₗ f = f ∘ₗ DM) : LinearMap.ker DM →ₗ[R] LinearMap.ker DN :=
  f.restrict fun x hx ↦ LinearMap.mem_ker.mpr <| by
    rw [← LinearMap.comp_apply, hf, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]

@[simp]
theorem coe_kerMap_apply (f : M →ₗ[R] N) {DM : Module.End R M} {DN : Module.End R N}
    (hf : DN ∘ₗ f = f ∘ₗ DM) (x : LinearMap.ker DM) : (kerMap f hf x : N) = f x := rfl

/-- Induced map `(M ⧸ range DM) →ₗ[R] (N ⧸ range DN)` from an equivariant map `f : M →ₗ[R] N`. -/
def cokerMap (f : M →ₗ[R] N) {DM : Module.End R M} {DN : Module.End R N}
    (hf : DN ∘ₗ f = f ∘ₗ DM) :
    (M ⧸ LinearMap.range DM) →ₗ[R] (N ⧸ LinearMap.range DN) :=
  (LinearMap.range DM).mapQ (LinearMap.range DN) f fun _ ⟨m, hm⟩ ↦ by
    rw [← hm]; exact ⟨f m, LinearMap.congr_fun hf m⟩

@[simp]
theorem cokerMap_mk (f : M →ₗ[R] N) {DM : Module.End R M} {DN : Module.End R N}
    (hf : DN ∘ₗ f = f ∘ₗ DM) (m : M) :
    cokerMap f hf (Submodule.Quotient.mk m) = Submodule.Quotient.mk (f m) := rfl

end KerCokerMaps

section SnakeDef

variable {A E Q : Type*} [AddCommGroup A] [Module R A]
  [AddCommGroup E] [Module R E] [AddCommGroup Q] [Module R Q]

/-- Existence of a preimage in `A` for `D_E e` when `p e ∈ ker D_Q`. -/
lemma snakeConnecting_exists {i : A →ₗ[R] E} {p : E →ₗ[R] Q}
    (hip : LinearMap.range i = LinearMap.ker p) (DE : Module.End R E) (DQ : Module.End R Q)
    (hDQ : DQ ∘ₗ p = p ∘ₗ DE) (q : LinearMap.ker DQ) (e : E) (he : p e = q.1) :
    ∃ a : A, i a = DE e := by
  rw [← LinearMap.mem_range, hip, LinearMap.mem_ker, ← LinearMap.comp_apply, ← hDQ,
    LinearMap.comp_apply, he]
  exact LinearMap.mem_ker.mp q.2

private lemma snakeConnecting_aux_wd {i : A →ₗ[R] E} {p : E →ₗ[R] Q}
    (hi : Function.Injective i) (hip : LinearMap.range i = LinearMap.ker p)
    (DA : Module.End R A) (DE : Module.End R E) (hDE : DE ∘ₗ i = i ∘ₗ DA)
    {e₁ e₂ : E} (he : p e₁ = p e₂) {a₁ a₂ : A} (ha₁ : i a₁ = DE e₁) (ha₂ : i a₂ = DE e₂) :
    (Submodule.Quotient.mk a₁ : A ⧸ LinearMap.range DA) = Submodule.Quotient.mk a₂ := by
  have he_ker : e₁ - e₂ ∈ LinearMap.range i := by
    rw [hip, LinearMap.mem_ker, map_sub, he, sub_self]
  obtain ⟨d, hd⟩ := he_ker
  have ha : a₁ - a₂ = DA d := hi <| by
    rw [map_sub, ha₁, ha₂, ← map_sub, ← hd, ← LinearMap.comp_apply, hDE, LinearMap.comp_apply]
  exact (Submodule.Quotient.eq _).mpr ⟨d, ha.symm⟩

/-- Equivariant snake lemma connecting homomorphism
`ker D_Q →ₗ[R] A ⧸ range D_A` for a short exact sequence `0 → A --i--> E --p--> Q → 0`
with commuting endomorphisms `(D_A, D_E, D_Q)`. -/
noncomputable def snakeConnecting (i : A →ₗ[R] E) (p : E →ₗ[R] Q)
    (hi : Function.Injective i) (hip : LinearMap.range i = LinearMap.ker p)
    (hp : Function.Surjective p) (DA : Module.End R A) (DE : Module.End R E)
    (DQ : Module.End R Q) (hDE : DE ∘ₗ i = i ∘ₗ DA) (hDQ : DQ ∘ₗ p = p ∘ₗ DE) :
    LinearMap.ker DQ →ₗ[R] (A ⧸ LinearMap.range DA) where
  toFun q := (LinearMap.range DA).mkQ
    (Classical.choose (snakeConnecting_exists hip DE DQ hDQ q _ (Function.surjInv_eq hp q.1)))
  map_add' q₁ q₂ := by
    classical
    let e₁ := Function.surjInv hp q₁.1
    let e₂ := Function.surjInv hp q₂.1
    let e₁₂ := Function.surjInv hp (q₁ + q₂).1
    have h1 := Classical.choose_spec (snakeConnecting_exists hip DE DQ hDQ q₁ e₁
      (Function.surjInv_eq hp q₁.1))
    have h2 := Classical.choose_spec (snakeConnecting_exists hip DE DQ hDQ q₂ e₂
      (Function.surjInv_eq hp q₂.1))
    have h12 := Classical.choose_spec (snakeConnecting_exists hip DE DQ hDQ (q₁ + q₂) e₁₂
      (Function.surjInv_eq hp (q₁ + q₂).1))
    simp only [Submodule.mkQ_apply, ← Submodule.Quotient.mk_add]
    refine snakeConnecting_aux_wd hi hip DA DE hDE ?_ h12 (by rw [map_add, map_add, h1, h2])
    rw [Function.surjInv_eq hp, map_add, Function.surjInv_eq hp, Function.surjInv_eq hp]; rfl
  map_smul' r q := by
    classical
    let e := Function.surjInv hp q.1
    let er := Function.surjInv hp (r • q).1
    have h := Classical.choose_spec (snakeConnecting_exists hip DE DQ hDQ q e
      (Function.surjInv_eq hp q.1))
    have hr := Classical.choose_spec (snakeConnecting_exists hip DE DQ hDQ (r • q) er
      (Function.surjInv_eq hp (r • q).1))
    simp only [Submodule.mkQ_apply, RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    refine snakeConnecting_aux_wd hi hip DA DE hDE ?_ hr (by rw [map_smul, map_smul, h])
    rw [Function.surjInv_eq hp, map_smul, Function.surjInv_eq hp]; rfl

/-- Explicit elementwise characterization of `snakeConnecting`: if `p e = q` and `i a = D_E e`,
then `snakeConnecting ⟨q, hq⟩ = Submodule.Quotient.mk a`. -/
theorem snakeConnecting_apply_of_eq (i : A →ₗ[R] E) (p : E →ₗ[R] Q)
    (hi : Function.Injective i) (hip : LinearMap.range i = LinearMap.ker p)
    (hp : Function.Surjective p) (DA : Module.End R A) (DE : Module.End R E)
    (DQ : Module.End R Q) (hDE : DE ∘ₗ i = i ∘ₗ DA) (hDQ : DQ ∘ₗ p = p ∘ₗ DE)
    (q : LinearMap.ker DQ) {e : E} (he : p e = q.1) {a : A} (ha : i a = DE e) :
    snakeConnecting i p hi hip hp DA DE DQ hDE hDQ q = Submodule.Quotient.mk a :=
  snakeConnecting_aux_wd hi hip DA DE hDE
    ((Function.surjInv_eq hp q.1).trans he.symm)
    (Classical.choose_spec (snakeConnecting_exists hip DE DQ hDQ q _ (Function.surjInv_eq hp q.1)))
    ha

theorem range_kerMap_eq_ker_snakeConnecting (i : A →ₗ[R] E) (p : E →ₗ[R] Q)
    (hi : Function.Injective i) (hip : LinearMap.range i = LinearMap.ker p)
    (hp : Function.Surjective p) (DA : Module.End R A) (DE : Module.End R E)
    (DQ : Module.End R Q) (hDE : DE ∘ₗ i = i ∘ₗ DA) (hDQ : DQ ∘ₗ p = p ∘ₗ DE) :
    LinearMap.range (kerMap p hDQ) =
      LinearMap.ker (snakeConnecting i p hi hip hp DA DE DQ hDE hDQ) := by
  ext q
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨e, rfl⟩
    rw [snakeConnecting_apply_of_eq i p hi hip hp DA DE DQ hDE hDQ _ rfl
      (a := 0) (by rw [map_zero]; exact (LinearMap.mem_ker.mp e.2).symm)]
    rfl
  · intro hq
    obtain ⟨e, he⟩ := hp q.1
    obtain ⟨a, ha⟩ := snakeConnecting_exists hip DE DQ hDQ q e he
    rw [snakeConnecting_apply_of_eq i p hi hip hp DA DE DQ hDE hDQ q he ha,
      Submodule.Quotient.mk_eq_zero] at hq
    obtain ⟨d, hd⟩ := hq
    refine ⟨⟨e - i d, LinearMap.mem_ker.mpr ?_⟩, Subtype.ext ?_⟩
    · rw [map_sub, ← ha, ← hd, ← LinearMap.comp_apply, ← hDE, LinearMap.comp_apply, sub_self]
    · have hpi : p (i d) = 0 := LinearMap.mem_ker.mp (hip ▸ ⟨d, rfl⟩)
      simp [map_sub, hpi, he]

/-- Exactness of `ker D_E --(kerMap p)--> ker D_Q --snakeConnecting--> A ⧸ range D_A`. -/
theorem exact_kerMap_snakeConnecting (i : A →ₗ[R] E) (p : E →ₗ[R] Q)
    (hi : Function.Injective i) (hip : LinearMap.range i = LinearMap.ker p)
    (hp : Function.Surjective p) (DA : Module.End R A) (DE : Module.End R E)
    (DQ : Module.End R Q) (hDE : DE ∘ₗ i = i ∘ₗ DA) (hDQ : DQ ∘ₗ p = p ∘ₗ DE) :
    Function.Exact (kerMap p hDQ) (snakeConnecting i p hi hip hp DA DE DQ hDE hDQ) :=
  LinearMap.exact_iff.mpr (range_kerMap_eq_ker_snakeConnecting i p hi hip hp DA DE DQ hDE hDQ).symm

theorem range_snakeConnecting_eq_ker_cokerMap (i : A →ₗ[R] E) (p : E →ₗ[R] Q)
    (hi : Function.Injective i) (hip : LinearMap.range i = LinearMap.ker p)
    (hp : Function.Surjective p) (DA : Module.End R A) (DE : Module.End R E)
    (DQ : Module.End R Q) (hDE : DE ∘ₗ i = i ∘ₗ DA) (hDQ : DQ ∘ₗ p = p ∘ₗ DE) :
    LinearMap.range (snakeConnecting i p hi hip hp DA DE DQ hDE hDQ) =
      LinearMap.ker (cokerMap i hDE) := by
  ext x
  induction x using Submodule.Quotient.induction_on with | H a => ?_
  simp only [LinearMap.mem_range, LinearMap.mem_ker, cokerMap_mk, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨e, he⟩ := hp q.1
    obtain ⟨a', ha'⟩ := snakeConnecting_exists hip DE DQ hDQ q e he
    rw [snakeConnecting_apply_of_eq i p hi hip hp DA DE DQ hDE hDQ q he ha',
      Submodule.Quotient.eq] at hq
    obtain ⟨d, hd⟩ := hq
    refine ⟨e - i d, ?_⟩
    rw [map_sub, ← ha', ← LinearMap.comp_apply, hDE, LinearMap.comp_apply, ← map_sub]
    have ha_eq : a' - DA d = a := by rw [hd, sub_sub_cancel]
    rw [ha_eq]
  · rintro ⟨e, he⟩
    have hpe : p e ∈ LinearMap.ker DQ := LinearMap.mem_ker.mpr <| by
      rw [← LinearMap.comp_apply, hDQ, LinearMap.comp_apply, he]
      exact LinearMap.mem_ker.mp (hip ▸ ⟨a, rfl⟩)
    refine ⟨⟨p e, hpe⟩, ?_⟩
    exact snakeConnecting_apply_of_eq i p hi hip hp DA DE DQ hDE hDQ ⟨p e, hpe⟩ rfl he.symm

/-- Exactness of `ker D_Q --snakeConnecting--> A ⧸ range D_A --(cokerMap i)--> E ⧸ range D_E`. -/
theorem exact_snakeConnecting_cokerMap (i : A →ₗ[R] E) (p : E →ₗ[R] Q)
    (hi : Function.Injective i) (hip : LinearMap.range i = LinearMap.ker p)
    (hp : Function.Surjective p) (DA : Module.End R A) (DE : Module.End R E)
    (DQ : Module.End R Q) (hDE : DE ∘ₗ i = i ∘ₗ DA) (hDQ : DQ ∘ₗ p = p ∘ₗ DE) :
    Function.Exact (snakeConnecting i p hi hip hp DA DE DQ hDE hDQ) (cokerMap i hDE) :=
  LinearMap.exact_iff.mpr
    (range_snakeConnecting_eq_ker_cokerMap i p hi hip hp DA DE DQ hDE hDQ).symm

/-- Replacing the inclusion `i` by `-i` negates the equivariant snake connecting map. -/
theorem snakeConnecting_neg_incl (i : A →ₗ[R] E) (p : E →ₗ[R] Q)
    (hi : Function.Injective i) (hip : LinearMap.range i = LinearMap.ker p)
    (hp : Function.Surjective p) (DA : Module.End R A) (DE : Module.End R E)
    (DQ : Module.End R Q) (hDE : DE ∘ₗ i = i ∘ₗ DA) (hDQ : DQ ∘ₗ p = p ∘ₗ DE)
    (q : LinearMap.ker DQ) :
    snakeConnecting (-i) p (fun _ _ h ↦ hi (neg_inj.mp h)) (by simp [hip]) hp DA DE DQ
        (by ext a; simp [LinearMap.congr_fun hDE a]) hDQ q =
      -snakeConnecting i p hi hip hp DA DE DQ hDE hDQ q := by
  obtain ⟨e, he⟩ := hp q.1
  obtain ⟨a, ha⟩ := snakeConnecting_exists hip DE DQ hDQ q e he
  rw [snakeConnecting_apply_of_eq i p hi hip hp DA DE DQ hDE hDQ q he ha,
    snakeConnecting_apply_of_eq (-i) p (fun _ _ h ↦ hi (neg_inj.mp h)) (by simp [hip]) hp
      DA DE DQ (by ext a; simp [LinearMap.congr_fun hDE a]) hDQ q he
      (a := -a) (by simp [ha]),
    ← Submodule.Quotient.mk_neg]

/-- Derived-category TR2 connecting homomorphism `derivedConnecting := -snakeConnecting`. -/
noncomputable def derivedConnecting (i : A →ₗ[R] E) (p : E →ₗ[R] Q)
    (hi : Function.Injective i) (hip : LinearMap.range i = LinearMap.ker p)
    (hp : Function.Surjective p) (DA : Module.End R A) (DE : Module.End R E)
    (DQ : Module.End R Q) (hDE : DE ∘ₗ i = i ∘ₗ DA) (hDQ : DQ ∘ₗ p = p ∘ₗ DE) :
    LinearMap.ker DQ →ₗ[R] (A ⧸ LinearMap.range DA) :=
  -snakeConnecting i p hi hip hp DA DE DQ hDE hDQ

@[simp]
theorem derivedConnecting_apply (i : A →ₗ[R] E) (p : E →ₗ[R] Q)
    (hi : Function.Injective i) (hip : LinearMap.range i = LinearMap.ker p)
    (hp : Function.Surjective p) (DA : Module.End R A) (DE : Module.End R E)
    (DQ : Module.End R Q) (hDE : DE ∘ₗ i = i ∘ₗ DA) (hDQ : DQ ∘ₗ p = p ∘ₗ DE)
    (q : LinearMap.ker DQ) :
    derivedConnecting i p hi hip hp DA DE DQ hDE hDQ q =
      -snakeConnecting i p hi hip hp DA DE DQ hDE hDQ q := rfl

end SnakeDef

section SnakeNaturality

variable {A₁ E₁ Q₁ A₂ E₂ Q₂ : Type*}
  [AddCommGroup A₁] [Module R A₁] [AddCommGroup E₁] [Module R E₁] [AddCommGroup Q₁] [Module R Q₁]
  [AddCommGroup A₂] [Module R A₂] [AddCommGroup E₂] [Module R E₂] [AddCommGroup Q₂] [Module R Q₂]

/-- Naturality of `snakeConnecting` along a morphism `(fA, fE, fQ)` of equivariant short exact
sequences. -/
theorem snakeConnecting_naturality
    {i₁ : A₁ →ₗ[R] E₁} {p₁ : E₁ →ₗ[R] Q₁} (hi₁ : Function.Injective i₁)
    (hip₁ : LinearMap.range i₁ = LinearMap.ker p₁) (hp₁ : Function.Surjective p₁)
    {DA₁ : Module.End R A₁} {DE₁ : Module.End R E₁} {DQ₁ : Module.End R Q₁}
    (hDE₁ : DE₁ ∘ₗ i₁ = i₁ ∘ₗ DA₁) (hDQ₁ : DQ₁ ∘ₗ p₁ = p₁ ∘ₗ DE₁)
    {i₂ : A₂ →ₗ[R] E₂} {p₂ : E₂ →ₗ[R] Q₂} (hi₂ : Function.Injective i₂)
    (hip₂ : LinearMap.range i₂ = LinearMap.ker p₂) (hp₂ : Function.Surjective p₂)
    {DA₂ : Module.End R A₂} {DE₂ : Module.End R E₂} {DQ₂ : Module.End R Q₂}
    (hDE₂ : DE₂ ∘ₗ i₂ = i₂ ∘ₗ DA₂) (hDQ₂ : DQ₂ ∘ₗ p₂ = p₂ ∘ₗ DE₂)
    (fA : A₁ →ₗ[R] A₂) (fE : E₁ →ₗ[R] E₂) (fQ : Q₁ →ₗ[R] Q₂)
    (hf_i : fE ∘ₗ i₁ = i₂ ∘ₗ fA) (hf_p : p₂ ∘ₗ fE = fQ ∘ₗ p₁)
    (hf_DA : DA₂ ∘ₗ fA = fA ∘ₗ DA₁) (hf_DE : DE₂ ∘ₗ fE = fE ∘ₗ DE₁)
    (hf_DQ : DQ₂ ∘ₗ fQ = fQ ∘ₗ DQ₁) (q : LinearMap.ker DQ₁) :
    snakeConnecting i₂ p₂ hi₂ hip₂ hp₂ DA₂ DE₂ DQ₂ hDE₂ hDQ₂ (kerMap fQ hf_DQ q) =
      cokerMap fA hf_DA (snakeConnecting i₁ p₁ hi₁ hip₁ hp₁ DA₁ DE₁ DQ₁ hDE₁ hDQ₁ q) := by
  obtain ⟨e₁, he₁⟩ := hp₁ q.1
  obtain ⟨a₁, ha₁⟩ := snakeConnecting_exists hip₁ DE₁ DQ₁ hDQ₁ q e₁ he₁
  rw [snakeConnecting_apply_of_eq i₁ p₁ hi₁ hip₁ hp₁ DA₁ DE₁ DQ₁ hDE₁ hDQ₁ q he₁ ha₁, cokerMap_mk]
  refine snakeConnecting_apply_of_eq i₂ p₂ hi₂ hip₂ hp₂ DA₂ DE₂ DQ₂ hDE₂ hDQ₂ (kerMap fQ hf_DQ q)
    (e := fE e₁) (by rw [← LinearMap.comp_apply, hf_p, LinearMap.comp_apply, he₁]; rfl)
    (a := fA a₁) ?_
  rw [← LinearMap.comp_apply, ← hf_i, LinearMap.comp_apply, ha₁,
    ← LinearMap.comp_apply, ← hf_DE, LinearMap.comp_apply]

/-- Induced endomorphism on `pullbackExt p f` from commuting endomorphisms `DB, DQ`. -/
def pullbackExtEndo {B C Q : Type*} [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup Q] [Module R Q]
    (p : B →ₗ[R] C) (f : Q →ₗ[R] C) (DB : Module.End R B) (DC : Module.End R C)
    (DQ : Module.End R Q) (hDB : DC ∘ₗ p = p ∘ₗ DB) (hDQ : DC ∘ₗ f = f ∘ₗ DQ) :
    Module.End R (pullbackExt p f) :=
  (DB.prodMap DQ).restrict fun ⟨b, q⟩ hbq ↦ (mem_pullbackExt p f).mpr <| by
    have h : p b = f q := (mem_pullbackExt p f).mp hbq
    change p (DB b) = f (DQ q)
    rw [← LinearMap.comp_apply, ← hDB, LinearMap.comp_apply, h,
      ← LinearMap.comp_apply, hDQ, LinearMap.comp_apply]

@[simp]
theorem pullbackExtEndo_apply_coe {B C Q : Type*} [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C] [AddCommGroup Q] [Module R Q]
    (p : B →ₗ[R] C) (f : Q →ₗ[R] C) (DB : Module.End R B) (DC : Module.End R C)
    (DQ : Module.End R Q) (hDB : DC ∘ₗ p = p ∘ₗ DB) (hDQ : DC ∘ₗ f = f ∘ₗ DQ)
    (x : pullbackExt p f) :
    (pullbackExtEndo p f DB DC DQ hDB hDQ x : B × Q) = (DB x.1.1, DQ x.1.2) := rfl

/-- Naturality of `snakeConnecting` under pulling back a short exact sequence along `f : Q → C`. -/
theorem snakeConnecting_pullback {A B C Q : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [AddCommGroup Q] [Module R Q]
    {i : A →ₗ[R] B} {p : B →ₗ[R] C} (hi : Function.Injective i)
    (hip_eq : LinearMap.range i = LinearMap.ker p) (hp : Function.Surjective p)
    (f : Q →ₗ[R] C) (DA : Module.End R A) (DB : Module.End R B) (DC : Module.End R C)
    (DQ : Module.End R Q) (hDA : DB ∘ₗ i = i ∘ₗ DA) (hDB : DC ∘ₗ p = p ∘ₗ DB)
    (hDQ : DC ∘ₗ f = f ∘ₗ DQ) (q : LinearMap.ker DQ) :
    have hip : p ∘ₗ i = 0 := LinearMap.range_le_ker_iff.mp (hip_eq ▸ le_rfl)
    snakeConnecting (pullbackExtIncl i p f hip) (pullbackExtProj p f)
        (pullbackExtIncl_injective hi p f hip) (range_pullbackExtIncl f hip hip_eq)
        (pullbackExtProj_surjective p f fun c _ ↦ hp c)
        DA (pullbackExtEndo p f DB DC DQ hDB hDQ) DQ
        (by
          ext a
          · exact LinearMap.congr_fun hDA a
          · simp)
        (by ext x; rfl) q =
      snakeConnecting i p hi hip_eq hp DA DB DC hDA hDB (kerMap f hDQ q) := by
  have hip : p ∘ₗ i = 0 := LinearMap.range_le_ker_iff.mp (hip_eq ▸ le_rfl)
  have hnat := snakeConnecting_naturality
    (DE₁ := pullbackExtEndo p f DB DC DQ hDB hDQ)
    (pullbackExtIncl_injective hi p f hip) (range_pullbackExtIncl f hip hip_eq)
    (pullbackExtProj_surjective p f fun c _ ↦ hp c)
    (by
      ext a
      · exact LinearMap.congr_fun hDA a
      · simp)
    (by ext x; rfl)
    hi hip_eq hp hDA hDB LinearMap.id (pullbackExtToB p f) f
    (by ext a; rfl) (pullbackExt_comm p f) rfl (by ext x; rfl) hDQ q
  have hcid : cokerMap (LinearMap.id : A →ₗ[R] A) (rfl : DA ∘ₗ LinearMap.id = LinearMap.id ∘ₗ DA) =
      LinearMap.id := by
    ext a; rfl
  rw [hcid, LinearMap.id_apply] at hnat
  exact hnat.symm

/-- Induced endomorphism on `pushoutExt i φ` from commuting endomorphisms `(DA, DE, DA')`. -/
def pushoutExtEndo {A E A' : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup E] [Module R E] [AddCommGroup A'] [Module R A']
    (i : A →ₗ[R] E) (φ : A →ₗ[R] A') (DA : Module.End R A) (DE : Module.End R E)
    (DA' : Module.End R A') (hDE : DE ∘ₗ i = i ∘ₗ DA) (hDA' : DA' ∘ₗ φ = φ ∘ₗ DA) :
    Module.End R (pushoutExt i φ) :=
  pushoutExtLift i φ (pushoutExtIncl i φ ∘ₗ DA') (pushoutExtFromE i φ ∘ₗ DE) <| by
    rw [LinearMap.comp_assoc, hDA', ← LinearMap.comp_assoc, ← pushoutExtFromE_comp_eq,
      LinearMap.comp_assoc, LinearMap.comp_assoc, hDE]

@[simp]
theorem pushoutExtEndo_mk {A E A' : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup E] [Module R E] [AddCommGroup A'] [Module R A']
    (i : A →ₗ[R] E) (φ : A →ₗ[R] A') (DA : Module.End R A) (DE : Module.End R E)
    (DA' : Module.End R A') (hDE : DE ∘ₗ i = i ∘ₗ DA) (hDA' : DA' ∘ₗ φ = φ ∘ₗ DA)
    (a' : A') (e : E) :
    pushoutExtEndo i φ DA DE DA' hDE hDA' (Submodule.Quotient.mk (a', e)) =
      Submodule.Quotient.mk (DA' a', DE e) := by
  simp only [pushoutExtEndo, pushoutExtLift_mk, LinearMap.comp_apply, pushoutExtIncl_apply,
    pushoutExtFromE_apply]
  rw [← Submodule.Quotient.mk_add]
  simp

/-- Naturality of `snakeConnecting` under pushing out a short exact sequence along `φ : A → A'`. -/
theorem snakeConnecting_pushout {A E Q A' : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup E] [Module R E] [AddCommGroup Q] [Module R Q] [AddCommGroup A'] [Module R A']
    {i : A →ₗ[R] E} {p : E →ₗ[R] Q} (hi : Function.Injective i)
    (hip_eq : LinearMap.range i = LinearMap.ker p) (hp : Function.Surjective p)
    (φ : A →ₗ[R] A') (DA : Module.End R A) (DE : Module.End R E) (DQ : Module.End R Q)
    (DA' : Module.End R A') (hDE : DE ∘ₗ i = i ∘ₗ DA) (hDQ : DQ ∘ₗ p = p ∘ₗ DE)
    (hDA' : DA' ∘ₗ φ = φ ∘ₗ DA) (q : LinearMap.ker DQ) :
    have hip : p ∘ₗ i = 0 := LinearMap.range_le_ker_iff.mp (hip_eq ▸ le_rfl)
    snakeConnecting (pushoutExtIncl i φ) (pushoutExtProj i p hip φ)
        (pushoutExtIncl_injective hi φ) (range_pushoutExtIncl hip hip_eq φ)
        (pushoutExtProj_surjective i hp hip φ)
        DA' (pushoutExtEndo i φ DA DE DA' hDE hDA') DQ
        (by ext a'; simp)
        (LinearMap.ext fun x ↦ by
          induction x using Submodule.Quotient.induction_on with | H x =>
          rcases x with ⟨a', e⟩
          simp only [LinearMap.comp_apply, pushoutExtProj_mk, pushoutExtEndo_mk]
          exact LinearMap.congr_fun hDQ e) q =
      cokerMap φ hDA' (snakeConnecting i p hi hip_eq hp DA DE DQ hDE hDQ q) := by
  have hip : p ∘ₗ i = 0 := LinearMap.range_le_ker_iff.mp (hip_eq ▸ le_rfl)
  have hnat := snakeConnecting_naturality
    (DE₂ := pushoutExtEndo i φ DA DE DA' hDE hDA') hi hip_eq hp hDE hDQ
    (pushoutExtIncl_injective hi φ) (range_pushoutExtIncl hip hip_eq φ)
    (pushoutExtProj_surjective i hp hip φ)
    (by ext a'; simp)
    (LinearMap.ext fun x ↦ by
      induction x using Submodule.Quotient.induction_on with | H x =>
      rcases x with ⟨a', e⟩
      simp only [LinearMap.comp_apply, pushoutExtProj_mk, pushoutExtEndo_mk]
      exact LinearMap.congr_fun hDQ e)
    φ (pushoutExtFromE i φ) LinearMap.id
    (pushoutExtFromE_comp_eq i φ) (pushoutExtProj_comp_pushoutExtFromE i p hip φ)
    hDA' (by ext e; simp) rfl q
  have hkid : kerMap (LinearMap.id : Q →ₗ[R] Q) (rfl : DQ ∘ₗ LinearMap.id = LinearMap.id ∘ₗ DQ) q =
      q := Subtype.ext rfl
  rw [hkid] at hnat
  exact hnat

end SnakeNaturality

section OpenClosedSnake

variable {A₁ A₂ B C₁ C₂ : Type*}
  [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
  [AddCommGroup B] [Module R B] [AddCommGroup C₁] [Module R C₁] [AddCommGroup C₂] [Module R C₂]

/-- In a `3 × 3` open-closed snake diagram, `f₂ ∘ hA = f₁` with `f₁` injective implies `hA` is
injective. -/
theorem openClosedSnake_injective {f₁ : A₁ →ₗ[R] B} {f₂ : A₂ →ₗ[R] B} (hf₁ : Function.Injective f₁)
    (hA : A₁ →ₗ[R] A₂) (hf_comm : f₂ ∘ₗ hA = f₁) : Function.Injective hA :=
  fun x y h ↦ hf₁ <| by
    rw [← hf_comm, LinearMap.comp_apply, LinearMap.comp_apply, h]

/-- In a `3 × 3` open-closed snake diagram, `hC ∘ g₁ = g₂` with `g₂` surjective implies `hC` is
surjective. -/
theorem openClosedSnake_surjective {g₁ : B →ₗ[R] C₁} {g₂ : B →ₗ[R] C₂}
    (hg₂ : Function.Surjective g₂) (hC : C₁ →ₗ[R] C₂) (hg_comm : hC ∘ₗ g₁ = g₂) :
    Function.Surjective hC :=
  fun c₂ ↦ let ⟨b, hb⟩ := hg₂ c₂; ⟨g₁ b, by rw [← LinearMap.comp_apply, hg_comm, hb]⟩

private lemma openClosedSnake_aux_ex {g₁ : B →ₗ[R] C₁} (hg₁ : Function.Surjective g₁)
    {f₂ : A₂ →ₗ[R] B} {g₂ : B →ₗ[R] C₂} (hfg₂ : LinearMap.range f₂ = LinearMap.ker g₂)
    (hC : C₁ →ₗ[R] C₂) (hg_comm : hC ∘ₗ g₁ = g₂) (c₁ : LinearMap.ker hC) :
    ∃ (b : B) (a₂ : A₂), g₁ b = c₁.1 ∧ f₂ a₂ = b := by
  obtain ⟨b, hb⟩ := hg₁ c₁.1
  have hgb : g₂ b = 0 := by
    rw [← hg_comm, LinearMap.comp_apply, hb]
    exact c₁.2
  obtain ⟨a₂, ha₂⟩ := hfg₂.symm ▸ LinearMap.mem_ker.mpr hgb
  exact ⟨b, a₂, hb, ha₂⟩

/-- Inverse map `(A₂ ⧸ range hA) →ₗ[R] ker hC` for `openClosedSnakeEquiv`. -/
def openClosedSnakeInv {f₁ : A₁ →ₗ[R] B} {g₁ : B →ₗ[R] C₁}
    (hfg₁ : LinearMap.range f₁ = LinearMap.ker g₁)
    {f₂ : A₂ →ₗ[R] B} {g₂ : B →ₗ[R] C₂} (hfg₂ : LinearMap.range f₂ = LinearMap.ker g₂)
    (hA : A₁ →ₗ[R] A₂) (hC : C₁ →ₗ[R] C₂) (hf_comm : f₂ ∘ₗ hA = f₁) (hg_comm : hC ∘ₗ g₁ = g₂) :
    (A₂ ⧸ LinearMap.range hA) →ₗ[R] LinearMap.ker hC :=
  (LinearMap.range hA).liftQ
    ((g₁ ∘ₗ f₂).codRestrict (LinearMap.ker hC) fun a₂ ↦ LinearMap.mem_ker.mpr <| by
      change hC (g₁ (f₂ a₂)) = 0
      rw [← LinearMap.comp_apply, hg_comm]
      exact LinearMap.mem_ker.mp (hfg₂ ▸ ⟨a₂, rfl⟩))
    (LinearMap.range_le_ker_iff.mpr <| by
      ext a₁
      change g₁ (f₂ (hA a₁)) = 0
      rw [← LinearMap.comp_apply (f := f₂), hf_comm]
      exact LinearMap.mem_ker.mp (hfg₁ ▸ ⟨a₁, rfl⟩))

/-- **3 × 3 open-closed support snake isomorphism**: given short exact rows
`0 → A₁ --f₁--> B --g₁--> C₁ → 0` and `0 → A₂ --f₂--> B --g₂--> C₂ → 0` connected by
`(hA, id_B, hC)`, there is a canonical `R`-linear equivalence `ker hC ≃ₗ[R] A₂ ⧸ range hA`. -/
noncomputable def openClosedSnakeEquiv {f₁ : A₁ →ₗ[R] B} {g₁ : B →ₗ[R] C₁}
    (hfg₁ : LinearMap.range f₁ = LinearMap.ker g₁) (hg₁ : Function.Surjective g₁)
    {f₂ : A₂ →ₗ[R] B} {g₂ : B →ₗ[R] C₂} (hf₂ : Function.Injective f₂)
    (hfg₂ : LinearMap.range f₂ = LinearMap.ker g₂)
    (hA : A₁ →ₗ[R] A₂) (hC : C₁ →ₗ[R] C₂) (hf_comm : f₂ ∘ₗ hA = f₁) (hg_comm : hC ∘ₗ g₁ = g₂) :
    LinearMap.ker hC ≃ₗ[R] (A₂ ⧸ LinearMap.range hA) :=
  LinearEquiv.symm <| LinearEquiv.ofBijective
    (openClosedSnakeInv hfg₁ hfg₂ hA hC hf_comm hg_comm) ⟨by
      refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
      induction x using Submodule.Quotient.induction_on with | H a₂ => ?_
      have hga : g₁ (f₂ a₂) = 0 := congrArg Subtype.val hx
      obtain ⟨a₁, ha₁⟩ := hfg₁.symm ▸ LinearMap.mem_ker.mpr hga
      have ha : a₂ = hA a₁ := hf₂ (by rw [← LinearMap.comp_apply, hf_comm, ha₁])
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨a₁, ha.symm⟩, fun c₁ ↦ by
      obtain ⟨b, a₂, hb, ha₂⟩ := openClosedSnake_aux_ex hg₁ hfg₂ hC hg_comm c₁
      exact ⟨Submodule.Quotient.mk a₂, Subtype.ext (by
        change g₁ (f₂ a₂) = c₁.1
        rw [ha₂, hb])⟩⟩

@[simp]
theorem openClosedSnakeEquiv_symm_mk {f₁ : A₁ →ₗ[R] B} {g₁ : B →ₗ[R] C₁}
    (hfg₁ : LinearMap.range f₁ = LinearMap.ker g₁) (hg₁ : Function.Surjective g₁)
    {f₂ : A₂ →ₗ[R] B} {g₂ : B →ₗ[R] C₂} (hf₂ : Function.Injective f₂)
    (hfg₂ : LinearMap.range f₂ = LinearMap.ker g₂)
    (hA : A₁ →ₗ[R] A₂) (hC : C₁ →ₗ[R] C₂) (hf_comm : f₂ ∘ₗ hA = f₁) (hg_comm : hC ∘ₗ g₁ = g₂)
    (a₂ : A₂) :
    ((openClosedSnakeEquiv hfg₁ hg₁ hf₂ hfg₂ hA hC hf_comm hg_comm).symm
        (Submodule.Quotient.mk a₂) : C₁) = g₁ (f₂ a₂) := rfl

/-- Elementwise characterization of `openClosedSnakeEquiv`: if `g₁ b = c₁` and `f₂ a₂ = b`, then
`openClosedSnakeEquiv c₁` is the class of `a₂` in `A₂ ⧸ range hA`. -/
theorem openClosedSnakeEquiv_apply_of_eq {f₁ : A₁ →ₗ[R] B} {g₁ : B →ₗ[R] C₁}
    (hfg₁ : LinearMap.range f₁ = LinearMap.ker g₁) (hg₁ : Function.Surjective g₁)
    {f₂ : A₂ →ₗ[R] B} {g₂ : B →ₗ[R] C₂} (hf₂ : Function.Injective f₂)
    (hfg₂ : LinearMap.range f₂ = LinearMap.ker g₂)
    (hA : A₁ →ₗ[R] A₂) (hC : C₁ →ₗ[R] C₂) (hf_comm : f₂ ∘ₗ hA = f₁) (hg_comm : hC ∘ₗ g₁ = g₂)
    (c₁ : LinearMap.ker hC) {b : B} (hb : g₁ b = c₁.1) {a₂ : A₂} (ha₂ : f₂ a₂ = b) :
    openClosedSnakeEquiv hfg₁ hg₁ hf₂ hfg₂ hA hC hf_comm hg_comm c₁ =
      Submodule.Quotient.mk a₂ := by
  symm
  rw [← LinearEquiv.symm_apply_eq]
  exact Subtype.ext (by
    rw [openClosedSnakeEquiv_symm_mk, ha₂, hb])

/-- Induced endomorphism on `A₂ ⧸ range hA` from commuting endomorphisms `(DA₁, DA₂)`. -/
def cokerMapEndo (hA : A₁ →ₗ[R] A₂) (DA₁ : Module.End R A₁) (DA₂ : Module.End R A₂)
    (hDA : DA₂ ∘ₗ hA = hA ∘ₗ DA₁) : Module.End R (A₂ ⧸ LinearMap.range hA) :=
  (LinearMap.range hA).mapQ (LinearMap.range hA) DA₂ fun _ ⟨a₁, ha₁⟩ ↦ by
    rw [← ha₁]; exact ⟨DA₁ a₁, (LinearMap.congr_fun hDA a₁).symm⟩

@[simp]
theorem cokerMapEndo_mk (hA : A₁ →ₗ[R] A₂) (DA₁ : Module.End R A₁)
    (DA₂ : Module.End R A₂) (hDA : DA₂ ∘ₗ hA = hA ∘ₗ DA₁) (a₂ : A₂) :
    cokerMapEndo hA DA₁ DA₂ hDA (Submodule.Quotient.mk a₂) = Submodule.Quotient.mk (DA₂ a₂) := rfl

/-- Endomorphism equivariance of `openClosedSnakeEquiv`: it intertwines the restriction of `DC₁`
to `ker hC` with the induced endomorphism `cokerMapEndo hA DA₁ DA₂ hDA` on `A₂ ⧸ range hA`. -/
theorem openClosedSnakeEquiv_equivariant {f₁ : A₁ →ₗ[R] B} {g₁ : B →ₗ[R] C₁}
    (hfg₁ : LinearMap.range f₁ = LinearMap.ker g₁) (hg₁ : Function.Surjective g₁)
    {f₂ : A₂ →ₗ[R] B} {g₂ : B →ₗ[R] C₂} (hf₂ : Function.Injective f₂)
    (hfg₂ : LinearMap.range f₂ = LinearMap.ker g₂)
    (hA : A₁ →ₗ[R] A₂) (hC : C₁ →ₗ[R] C₂) (hf_comm : f₂ ∘ₗ hA = f₁) (hg_comm : hC ∘ₗ g₁ = g₂)
    (DA₁ : Module.End R A₁) (DA₂ : Module.End R A₂) (DB : Module.End R B)
    (DC₁ : Module.End R C₁) (DC₂ : Module.End R C₂)
    (hDB₂ : DB ∘ₗ f₂ = f₂ ∘ₗ DA₂) (hDC₁ : DC₁ ∘ₗ g₁ = g₁ ∘ₗ DB)
    (hDA : DA₂ ∘ₗ hA = hA ∘ₗ DA₁) (hDC : DC₂ ∘ₗ hC = hC ∘ₗ DC₁) (c₁ : LinearMap.ker hC) :
    openClosedSnakeEquiv hfg₁ hg₁ hf₂ hfg₂ hA hC hf_comm hg_comm
        (DC₁.restrict (fun x hx ↦ LinearMap.mem_ker.mpr <| by
          rw [← LinearMap.comp_apply, ← hDC, LinearMap.comp_apply, LinearMap.mem_ker.mp hx,
            map_zero]) c₁) =
      cokerMapEndo hA DA₁ DA₂ hDA
        (openClosedSnakeEquiv hfg₁ hg₁ hf₂ hfg₂ hA hC hf_comm hg_comm c₁) := by
  let e := openClosedSnakeEquiv hfg₁ hg₁ hf₂ hfg₂ hA hC hf_comm hg_comm
  obtain ⟨b, a₂, hb, ha₂⟩ := openClosedSnake_aux_ex hg₁ hfg₂ hC hg_comm c₁
  have h1 : e c₁ = Submodule.Quotient.mk a₂ :=
    openClosedSnakeEquiv_apply_of_eq hfg₁ hg₁ hf₂ hfg₂ hA hC hf_comm hg_comm c₁ hb ha₂
  let dC₁ : Module.End R (LinearMap.ker hC) :=
    DC₁.restrict fun x hx ↦ LinearMap.mem_ker.mpr <| by
      rw [← LinearMap.comp_apply, ← hDC, LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero]
  have hb' : g₁ (DB b) = (dC₁ c₁ : C₁) := by
    change g₁ (DB b) = DC₁ c₁.1
    rw [← hb, ← LinearMap.comp_apply, ← hDC₁, LinearMap.comp_apply]
  have ha₂' : f₂ (DA₂ a₂) = DB b := by
    rw [← ha₂, ← LinearMap.comp_apply, ← hDB₂, LinearMap.comp_apply]
  have h2 : e (dC₁ c₁) = Submodule.Quotient.mk (DA₂ a₂) :=
    openClosedSnakeEquiv_apply_of_eq hfg₁ hg₁ hf₂ hfg₂ hA hC hf_comm hg_comm (dC₁ c₁) hb' ha₂'
  change e (dC₁ c₁) = cokerMapEndo hA DA₁ DA₂ hDA (e c₁)
  rw [h1, h2, cokerMapEndo_mk]

end OpenClosedSnake

end EquivariantSnake

end LinearMap
