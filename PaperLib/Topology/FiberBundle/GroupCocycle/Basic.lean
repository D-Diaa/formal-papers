module

public import TauCeti.Topology.FiberBundle.GroupCocycle

/-!
# Topological Nonabelian First Čech Cohomology and Functoriality

Continuous group-valued `1`-cocycles (`TauCeti.IsContinuousGroupCocycle`), continuous `0`-cochain
cohomology (`TauCeti.IsContinuousCohomologous`), and the pointed topological nonabelian first Čech
cohomology set `TauCeti.TopologicalCechH1 G U` for arbitrary indexed families `U : ι → Set B` and
topological groups `G`. We establish cocycle algebra, the bridge to
`TauCeti.fiberBundleCoreOfGroupCocycle`, contravariant index-independent refinement maps, base-map
pullbacks, and covariant coefficient homomorphisms.

## Main declarations

* `TauCeti.IsContinuousGroupCocycle`, `TauCeti.IsContinuousCohomologous`,
  `TauCeti.continuousCohomologousSetoid`, `TauCeti.TopologicalCechH1`: continuous `G`-cocycles,
  `0`-cochain cohomology, and pointed topological first Čech cohomology with `mk`, `ind`, `lift`,
  `one`, `refine`, `refine_eq_refine`, `pullback`, and `map`.
-/

public section

open Bundle Filter MulOpposite Set Topology

namespace TauCeti

/-! ### Continuous group cocycles and continuous cohomology -/

section CocycleDefs

variable {ι κ ν B B' B'' G H K : Type*}
  [TopologicalSpace B] [TopologicalSpace B'] [TopologicalSpace B'']
  [Group G] [TopologicalSpace G]
  [Group H] [TopologicalSpace H]
  [Group K] [TopologicalSpace K]

/-- A family `c : ι → ι → B → G` is a *continuous `G`-cocycle* on `U : ι → Set B` if it satisfies
`c j k b * c i j b = c i k b` on every triple overlap `U i ∩ U j ∩ U k` and each `c i j` is
continuous on `U i ∩ U j`. -/
def IsContinuousGroupCocycle (U : ι → Set B) (c : ι → ι → B → G) : Prop :=
  (∀ i j k b, b ∈ U i ∩ U j ∩ U k → c j k b * c i j b = c i k b) ∧
    ∀ i j, ContinuousOn (c i j) (U i ∩ U j)

/-- Definitional unfolding of `IsContinuousGroupCocycle`. -/
theorem isContinuousGroupCocycle_def {U : ι → Set B} {c : ι → ι → B → G} :
    IsContinuousGroupCocycle U c =
      ((∀ i j k b, b ∈ U i ∩ U j ∩ U k → c j k b * c i j b = c i k b) ∧
        ∀ i j, ContinuousOn (c i j) (U i ∩ U j)) := (rfl)

/-- Equivalence characterization of `IsContinuousGroupCocycle` by the triple-overlap cocycle law
and overlap continuity. -/
@[grind =]
theorem isContinuousGroupCocycle_iff {U : ι → Set B} {c : ι → ι → B → G} :
    IsContinuousGroupCocycle U c ↔
      (∀ i j k b, b ∈ U i ∩ U j ∩ U k → c j k b * c i j b = c i k b) ∧
        ∀ i j, ContinuousOn (c i j) (U i ∩ U j) := Iff.rfl

/-- Two families `c, c' : ι → ι → B → G` are *continuously cohomologous* on `U : ι → Set B` if
`c' i j b = (h j b)⁻¹ * c i j b * h i b` on every overlap `U i ∩ U j` for some `0`-cochain `h`
with each `h i` continuous on `U i`. -/
def IsContinuousCohomologous (U : ι → Set B) (c c' : ι → ι → B → G) : Prop :=
  ∃ h : ι → B → G, (∀ i, ContinuousOn (h i) (U i)) ∧
    ∀ i j b, b ∈ U i ∩ U j → c' i j b = (h j b)⁻¹ * c i j b * h i b

/-- Definitional unfolding of `IsContinuousCohomologous`. -/
theorem isContinuousCohomologous_def {U : ι → Set B} {c c' : ι → ι → B → G} :
    IsContinuousCohomologous U c c' =
      (∃ h : ι → B → G, (∀ i, ContinuousOn (h i) (U i)) ∧
        ∀ i j b, b ∈ U i ∩ U j → c' i j b = (h j b)⁻¹ * c i j b * h i b) := (rfl)

/-- Equivalence characterization of `IsContinuousCohomologous` via a continuous `0`-cochain. -/
@[grind =]
theorem isContinuousCohomologous_iff {U : ι → Set B} {c c' : ι → ι → B → G} :
    IsContinuousCohomologous U c c' ↔
      ∃ h : ι → B → G, (∀ i, ContinuousOn (h i) (U i)) ∧
        ∀ i j b, b ∈ U i ∩ U j → c' i j b = (h j b)⁻¹ * c i j b * h i b := Iff.rfl

namespace IsContinuousGroupCocycle

variable {U : ι → Set B} {c : ι → ι → B → G}

/-- The triple-overlap multiplication law of a continuous `G`-cocycle. -/
theorem mul_eq (hc : IsContinuousGroupCocycle U c) (i j k : ι) (b : B)
    (hb : b ∈ U i ∩ U j ∩ U k) : c j k b * c i j b = c i k b := hc.1 i j k b hb

/-- Overlap continuity of each transition map `c i j` on `U i ∩ U j`. -/
theorem continuousOn (hc : IsContinuousGroupCocycle U c) (i j : ι) :
    ContinuousOn (c i j) (U i ∩ U j) := hc.2 i j

/-- The constant identity cocycle `1` on any family `U`. -/
theorem one : IsContinuousGroupCocycle U fun _ _ _ ↦ (1 : G) :=
  ⟨fun _ _ _ _ _ ↦ mul_one 1, fun _ _ ↦ continuousOn_const⟩

/-- Every continuous `G`-cocycle takes the identity value `1` on each diagonal member `U i`. -/
theorem self (hc : IsContinuousGroupCocycle U c) (i : ι) {b : B} (hb : b ∈ U i) :
    c i i b = 1 := groupCocycle_self U c hc.mul_eq i hb

/-- Reversing chart indices on `U i ∩ U j` inverts the transition value. -/
theorem symm (hc : IsContinuousGroupCocycle U c) (i j : ι) {b : B} (hb : b ∈ U i ∩ U j) :
    c j i b = (c i j b)⁻¹ := groupCocycle_symm U c hc.mul_eq i j hb

/-- On `U a ∩ U i ∩ U j`, `c i j b` factors through chart `a` as `c a j b * (c a i b)⁻¹`. -/
theorem eq_mul_inv (hc : IsContinuousGroupCocycle U c) {a i j : ι} {b : B}
    (hb : b ∈ U a ∩ U i ∩ U j) : c i j b = c a j b * (c a i b)⁻¹ :=
  eq_mul_inv_of_mul_eq (hc.mul_eq a i j b hb)

/-- Restricting a continuous `G`-cocycle along a refinement `V k ⊆ U (τ k)` yields a continuous
`G`-cocycle on `V`. -/
theorem comp (hc : IsContinuousGroupCocycle U c) {V : κ → Set B} (τ : κ → ι)
    (hτ : ∀ k, V k ⊆ U (τ k)) : IsContinuousGroupCocycle V fun k l ↦ c (τ k) (τ l) :=
  ⟨fun k l m b hb ↦ hc.mul_eq _ _ _ b ⟨⟨hτ k hb.1.1, hτ l hb.1.2⟩, hτ m hb.2⟩,
    fun k l ↦ (hc.continuousOn _ _).mono (inter_subset_inter (hτ k) (hτ l))⟩

/-- Pulling back a continuous `G`-cocycle along a continuous map `f : B' → B` yields a continuous
`G`-cocycle on `fun i ↦ f ⁻¹' U i`. -/
theorem pullback (hc : IsContinuousGroupCocycle U c) {f : B' → B} (hf : Continuous f) :
    IsContinuousGroupCocycle (fun i ↦ f ⁻¹' U i) (fun i j b' ↦ c i j (f b')) :=
  ⟨fun i j k b' hb' ↦ hc.mul_eq i j k (f b') hb',
    fun i j ↦ (hc.continuousOn i j).comp hf.continuousOn fun _ hb' ↦ hb'⟩

/-- Postcomposing a continuous `G`-cocycle with a continuous homomorphism `φ : G →* H` yields a
continuous `H`-cocycle on `U`. -/
theorem map (hc : IsContinuousGroupCocycle U c) (φ : G →* H) (hφ : Continuous φ) :
    IsContinuousGroupCocycle U fun i j b ↦ φ (c i j b) :=
  ⟨fun i j k b hb ↦ by rw [← map_mul, hc.mul_eq i j k b hb],
    fun i j ↦ hφ.comp_continuousOn (hc.continuousOn i j)⟩

/-- Bridge packaging `hc : IsContinuousGroupCocycle U c` on an open cover into
`TauCeti.fiberBundleCoreOfGroupCocycle` for any continuous left `G`-space `F`. -/
def fiberBundleCore (hc : IsContinuousGroupCocycle U c) (F : Type*) [TopologicalSpace F]
    [MulAction G F] [ContinuousSMul G F] (hU : ∀ i, IsOpen (U i)) (indexAt : B → ι)
    (hindex : ∀ b, b ∈ U (indexAt b)) : FiberBundleCore ι B F :=
  fiberBundleCoreOfGroupCocycle U c hc.mul_eq F hU indexAt hindex hc.continuousOn

/-- Definitional unfolding of `IsContinuousGroupCocycle.fiberBundleCore`. -/
theorem fiberBundleCore_def (hc : IsContinuousGroupCocycle U c) (F : Type*) [TopologicalSpace F]
    [MulAction G F] [ContinuousSMul G F] (hU : ∀ i, IsOpen (U i)) (indexAt : B → ι)
    (hindex : ∀ b, b ∈ U (indexAt b)) :
    hc.fiberBundleCore F hU indexAt hindex =
      fiberBundleCoreOfGroupCocycle U c hc.mul_eq F hU indexAt hindex hc.continuousOn := (rfl)

/-- Two refinement index maps `τ, τ' : κ → ι` restrict a continuous `G`-cocycle `c` to continuously
cohomologous cocycles on `V`, witnessed by `k ↦ c (τ' k) (τ k)`. -/
theorem isContinuousCohomologous_comp (hc : IsContinuousGroupCocycle U c)
    {V : κ → Set B} (τ τ' : κ → ι) (hτ : ∀ k, V k ⊆ U (τ k)) (hτ' : ∀ k, V k ⊆ U (τ' k)) :
    IsContinuousCohomologous V (fun k l ↦ c (τ k) (τ l)) fun k l ↦ c (τ' k) (τ' l) := by
  refine ⟨fun k ↦ c (τ' k) (τ k),
    fun k ↦ (hc.continuousOn _ _).mono fun b hb ↦ ⟨hτ' k hb, hτ k hb⟩, fun k l b hb ↦ ?_⟩
  rw [mul_assoc, hc.mul_eq _ _ _ b ⟨⟨hτ' k hb.1, hτ k hb.1⟩, hτ l hb.2⟩]
  exact eq_inv_mul_of_mul_eq (hc.mul_eq _ _ _ b ⟨⟨hτ' k hb.1, hτ' l hb.2⟩, hτ l hb.2⟩)

end IsContinuousGroupCocycle

namespace IsContinuousCohomologous

variable {U : ι → Set B} {c c' c'' : ι → ι → B → G}

/-- Families agreeing on every overlap `U i ∩ U j` are continuously cohomologous via `1`. -/
theorem of_eqOn (h : ∀ i j, EqOn (c i j) (c' i j) (U i ∩ U j)) :
    IsContinuousCohomologous U c c' :=
  ⟨fun _ _ ↦ 1, fun _ ↦ continuousOn_const, fun i j b hb ↦ by simp [h i j hb]⟩

/-- Reflexivity of continuous cohomology. -/
@[refl]
theorem refl (c : ι → ι → B → G) : IsContinuousCohomologous U c c :=
  of_eqOn fun _ _ ↦ eqOn_refl _ _

/-- Symmetry of continuous cohomology when inversion in `G` is continuous. -/
theorem symm [ContinuousInv G] (h : IsContinuousCohomologous U c c') :
    IsContinuousCohomologous U c' c := by
  obtain ⟨h, hh, hcc'⟩ := h
  exact ⟨fun i b ↦ (h i b)⁻¹, fun i ↦ (hh i).inv, fun i j b hb ↦ by simp [hcc' i j b hb, mul_assoc]⟩

/-- Transitivity of continuous cohomology when multiplication in `G` is continuous. -/
theorem trans [ContinuousMul G] (h : IsContinuousCohomologous U c c')
    (h' : IsContinuousCohomologous U c' c'') : IsContinuousCohomologous U c c'' := by
  obtain ⟨h, hh, hcc'⟩ := h
  obtain ⟨h', hh', hc'c''⟩ := h'
  exact ⟨fun i b ↦ h i b * h' i b, fun i ↦ (hh i).mul (hh' i),
    fun i j b hb ↦ by simp [hc'c'' i j b hb, hcc' i j b hb, mul_assoc]⟩

/-- Restricting continuously cohomologous families along `V k ⊆ U (τ k)` preserves cohomology. -/
theorem comp (h : IsContinuousCohomologous U c c') {V : κ → Set B} (τ : κ → ι)
    (hτ : ∀ k, V k ⊆ U (τ k)) :
    IsContinuousCohomologous V (fun k l ↦ c (τ k) (τ l)) fun k l ↦ c' (τ k) (τ l) := by
  obtain ⟨h, hh, hcc'⟩ := h
  exact ⟨fun k ↦ h (τ k), fun k ↦ (hh (τ k)).mono (hτ k),
    fun k l b hb ↦ hcc' _ _ b ⟨hτ k hb.1, hτ l hb.2⟩⟩

/-- Pulling back continuously cohomologous families along a continuous map `f : B' → B`. -/
theorem pullback (h : IsContinuousCohomologous U c c') {f : B' → B} (hf : Continuous f) :
    IsContinuousCohomologous (fun i ↦ f ⁻¹' U i)
      (fun i j b' ↦ c i j (f b')) (fun i j b' ↦ c' i j (f b')) := by
  obtain ⟨h, hh, hcc'⟩ := h
  exact ⟨fun i b' ↦ h i (f b'), fun i ↦ (hh i).comp hf.continuousOn fun _ hb' ↦ hb',
    fun i j b' hb' ↦ hcc' i j (f b') hb'⟩

/-- Postcomposing continuously cohomologous families with a continuous homomorphism `φ : G →* H`. -/
theorem map (h : IsContinuousCohomologous U c c') (φ : G →* H) (hφ : Continuous φ) :
    IsContinuousCohomologous U (fun i j b ↦ φ (c i j b)) (fun i j b ↦ φ (c' i j b)) := by
  obtain ⟨h, hh, hcc'⟩ := h
  refine ⟨fun i b ↦ φ (h i b), fun i ↦ hφ.comp_continuousOn (hh i), fun i j b hb ↦ ?_⟩
  dsimp only
  rw [hcc' i j b hb, map_mul, map_mul, map_inv]

end IsContinuousCohomologous

/-! ### Topological nonabelian first Čech cohomology `TopologicalCechH1` -/

variable (G) in
/-- Equivalence setoid of continuous cohomology on the subtype of continuous `G`-cocycles on `U`. -/
def continuousCohomologousSetoid [IsTopologicalGroup G] (U : ι → Set B) :
    Setoid {c : ι → ι → B → G // IsContinuousGroupCocycle U c} where
  r c c' := IsContinuousCohomologous U c.1 c'.1
  iseqv := ⟨fun c ↦ .refl c.1, .symm, .trans⟩

variable (G) in
/-- Definitional unfolding of the relation of `continuousCohomologousSetoid`. -/
theorem continuousCohomologousSetoid_rel [IsTopologicalGroup G] (U : ι → Set B)
    (c c' : {c : ι → ι → B → G // IsContinuousGroupCocycle U c}) :
    (continuousCohomologousSetoid G U).r c c' = IsContinuousCohomologous U c.1 c'.1 := (rfl)

variable (G) in
/-- Characterization of setoid equivalence in `continuousCohomologousSetoid`. -/
@[grind =]
theorem continuousCohomologousSetoid_equiv_iff [IsTopologicalGroup G] {U : ι → Set B}
    {c c' : {c : ι → ι → B → G // IsContinuousGroupCocycle U c}} :
    @HasEquiv.Equiv _ (@instHasEquivOfSetoid _ (continuousCohomologousSetoid G U)) c c' ↔
      IsContinuousCohomologous U c.1 c'.1 := Iff.rfl

variable (G) in
/-- The *topological nonabelian first Čech cohomology set* `ČH¹(U, G)` of `U : ι → Set B` with
coefficients in a topological group `G`: the quotient of continuous `G`-cocycles on `U` by
continuous cohomology, pointed by the class `1` of the constant identity cocycle. -/
def TopologicalCechH1 [IsTopologicalGroup G] (U : ι → Set B) : Type _ :=
  Quotient (continuousCohomologousSetoid G U)

namespace TopologicalCechH1

section Functoriality

variable [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
  {U : ι → Set B} {V : κ → Set B} {W : ν → Set B}

/-- The cohomology class in `TopologicalCechH1 G U` represented by a continuous `G`-cocycle `c`. -/
def mk (c : ι → ι → B → G) (hc : IsContinuousGroupCocycle U c) : TopologicalCechH1 G U :=
  Quotient.mk (continuousCohomologousSetoid G U) ⟨c, hc⟩

/-- Two continuous `G`-cocycles have equal classes iff they are continuously cohomologous on `U`. -/
theorem mk_eq_mk_iff {c c' : ι → ι → B → G} {hc : IsContinuousGroupCocycle U c}
    {hc' : IsContinuousGroupCocycle U c'} :
    mk c hc = mk c' hc' ↔ IsContinuousCohomologous U c c' := Quotient.eq

/-- Induction principle for `TopologicalCechH1 G U`. -/
@[elab_as_elim]
theorem ind {motive : TopologicalCechH1 G U → Prop}
    (mk : ∀ c hc, motive (mk c hc)) (x : TopologicalCechH1 G U) : motive x :=
  Quotient.ind (fun c ↦ mk c.1 c.2) x

/-- Descend a cohomology-invariant function of continuous `G`-cocycles to `TopologicalCechH1 G U`.
-/
def lift {α : Sort*} (f : ∀ c : ι → ι → B → G, IsContinuousGroupCocycle U c → α)
    (hf : ∀ c c' hc hc', IsContinuousCohomologous U c c' → f c hc = f c' hc') :
    TopologicalCechH1 G U → α :=
  Quotient.lift (s := continuousCohomologousSetoid G U) (fun c ↦ f c.1 c.2)
    fun c c' h ↦ hf c.1 c'.1 c.2 c'.2
      ((continuousCohomologousSetoid_equiv_iff G).mp h)

/-- Computation rule for `TopologicalCechH1.lift` on a cocycle class `mk c hc`. -/
@[simp, grind =]
theorem lift_mk {α : Sort*} (f : ∀ c : ι → ι → B → G, IsContinuousGroupCocycle U c → α)
    (hf : ∀ c c' hc hc', IsContinuousCohomologous U c c' → f c hc = f c' hc')
    (c : ι → ι → B → G) (hc : IsContinuousGroupCocycle U c) : lift f hf (mk c hc) = f c hc := (rfl)

/-- Uniqueness of functions out of `TopologicalCechH1 G U` prescribed on cocycle classes. -/
theorem lift_unique {α : Sort*} (f : ∀ c : ι → ι → B → G, IsContinuousGroupCocycle U c → α)
    (hf : ∀ c c' hc hc', IsContinuousCohomologous U c c' → f c hc = f c' hc')
    (g : TopologicalCechH1 G U → α) (hg : ∀ c hc, g (mk c hc) = f c hc) : g = lift f hf :=
  funext <| ind hg

/-- Basepoint of `TopologicalCechH1 G U`: the cohomology class of the constant cocycle `1`. -/
instance instOne : One (TopologicalCechH1 G U) := ⟨mk (fun _ _ _ ↦ 1) .one⟩

/-- Definitional unfolding of `(1 : TopologicalCechH1 G U)`. -/
theorem one_def : (1 : TopologicalCechH1 G U) = mk (fun _ _ _ ↦ 1) .one := (rfl)

/-- Coboundary criterion: `mk c hc = 1` iff `c i j b = (h j b)⁻¹ * h i b` on every overlap
`U i ∩ U j` for functions `h i : B → G` continuous on `U i`. -/
theorem mk_eq_one_iff {c : ι → ι → B → G} {hc : IsContinuousGroupCocycle U c} :
    mk c hc = 1 ↔ ∃ h : ι → B → G, (∀ i, ContinuousOn (h i) (U i)) ∧
      ∀ i j b, b ∈ U i ∩ U j → c i j b = (h j b)⁻¹ * h i b := by
  rw [one_def, mk_eq_mk_iff]
  refine ⟨fun hcoh ↦ ?_, fun ⟨h, hh, hch⟩ ↦
    IsContinuousCohomologous.symm ⟨h, hh, fun i j b hb ↦ by simpa using hch i j b hb⟩⟩
  obtain ⟨h, hh, h1c⟩ := hcoh.symm
  exact ⟨h, hh, fun i j b hb ↦ by simpa using h1c i j b hb⟩

/-- Contravariant refinement map `TopologicalCechH1 G U → TopologicalCechH1 G V` along a refinement
`V k ⊆ U (τ k)`. -/
def refine (τ : κ → ι) (hτ : ∀ k, V k ⊆ U (τ k)) :
    TopologicalCechH1 G U → TopologicalCechH1 G V :=
  lift (fun c hc ↦ mk (fun k l ↦ c (τ k) (τ l)) (hc.comp τ hτ))
    fun _ _ _ _ h ↦ mk_eq_mk_iff.2 (h.comp τ hτ)

/-- Evaluation of `TopologicalCechH1.refine` on a cocycle class `mk c hc`. -/
@[simp, grind =]
theorem refine_mk (τ : κ → ι) (hτ : ∀ k, V k ⊆ U (τ k)) (c : ι → ι → B → G)
    (hc : IsContinuousGroupCocycle U c) :
    refine τ hτ (mk c hc) = mk (fun k l ↦ c (τ k) (τ l)) (hc.comp τ hτ) := (rfl)

/-- Refinement preserves the basepoint `1`. -/
@[simp, grind =]
theorem refine_one (τ : κ → ι) (hτ : ∀ k, V k ⊆ U (τ k)) :
    refine τ hτ (1 : TopologicalCechH1 G U) = 1 := (rfl)

/-- Refinement along the identity index map is the identity on `TopologicalCechH1 G U`. -/
@[simp, grind =]
theorem refine_id (x : TopologicalCechH1 G U) : refine id (fun _ ↦ subset_rfl) x = x :=
  ind (fun _ _ ↦ rfl) x

/-- Contravariant functoriality of refinement: refining along `τ` and then `σ` equals `τ ∘ σ`. -/
@[simp, grind =]
theorem refine_refine (τ : κ → ι) (hτ : ∀ k, V k ⊆ U (τ k)) (σ : ν → κ)
    (hσ : ∀ m, W m ⊆ V (σ m)) (x : TopologicalCechH1 G U) :
    refine σ hσ (refine τ hτ x) = refine (τ ∘ σ) (fun m ↦ (hσ m).trans (hτ (σ m))) x :=
  ind (fun _ _ ↦ rfl) x

/-- Index-independence of refinement: any two refinement index maps `τ, τ' : κ → ι` induce the same
map `TopologicalCechH1 G U → TopologicalCechH1 G V`. -/
theorem refine_eq_refine (τ τ' : κ → ι) (hτ : ∀ k, V k ⊆ U (τ k)) (hτ' : ∀ k, V k ⊆ U (τ' k)) :
    refine τ hτ = (refine τ' hτ' : TopologicalCechH1 G U → TopologicalCechH1 G V) :=
  funext <| ind fun _ hc ↦ mk_eq_mk_iff.2 (hc.isContinuousCohomologous_comp τ τ' hτ hτ')

/-- Contravariant pullback map along a continuous base map `f : C(B', B)`. -/
def pullback (f : C(B', B)) :
    TopologicalCechH1 G U → TopologicalCechH1 G (fun i ↦ f ⁻¹' U i) :=
  lift (fun c hc ↦ mk (fun i j b' ↦ c i j (f b')) (hc.pullback f.continuous))
    fun _ _ _ _ h ↦ mk_eq_mk_iff.2 (h.pullback f.continuous)

/-- Evaluation of `TopologicalCechH1.pullback` on a cocycle class `mk c hc`. -/
@[simp, grind =]
theorem pullback_mk (f : C(B', B)) (c : ι → ι → B → G) (hc : IsContinuousGroupCocycle U c) :
    pullback f (mk c hc) = mk (fun i j b' ↦ c i j (f b')) (hc.pullback f.continuous) := (rfl)

/-- Base-map pullback preserves the basepoint `1`. -/
@[simp, grind =]
theorem pullback_one (f : C(B', B)) : pullback f (1 : TopologicalCechH1 G U) = 1 := (rfl)

/-- Pulling back along `ContinuousMap.id B` is the identity on `TopologicalCechH1 G U`. -/
@[simp, grind =]
theorem pullback_id (x : TopologicalCechH1 G U) : pullback (ContinuousMap.id B) x = x :=
  ind (fun _ _ ↦ rfl) x

/-- Contravariant composition law `(f.comp g)^* = g^* ∘ f^*` for `TopologicalCechH1.pullback`. -/
@[simp, grind =]
theorem pullback_comp (f : C(B', B)) (g : C(B'', B')) (x : TopologicalCechH1 G U) :
    pullback g (pullback f x) = pullback (f.comp g) x :=
  ind (fun _ _ ↦ rfl) x

/-- Covariant coefficient map along a continuous group homomorphism `φ : G →* H`. -/
def map (φ : G →* H) (hφ : Continuous φ) : TopologicalCechH1 G U → TopologicalCechH1 H U :=
  lift (fun c hc ↦ mk (fun i j b ↦ φ (c i j b)) (hc.map φ hφ))
    fun _ _ _ _ h ↦ mk_eq_mk_iff.2 (h.map φ hφ)

/-- Evaluation of `TopologicalCechH1.map` on a cocycle class `mk c hc`. -/
@[simp, grind =]
theorem map_mk (φ : G →* H) (hφ : Continuous φ) (c : ι → ι → B → G)
    (hc : IsContinuousGroupCocycle U c) :
    map φ hφ (mk c hc) = mk (fun i j b ↦ φ (c i j b)) (hc.map φ hφ) := (rfl)

/-- Coefficient pushforward preserves the basepoint `1`. -/
@[simp, grind =]
theorem map_one (φ : G →* H) (hφ : Continuous φ) :
    map φ hφ (1 : TopologicalCechH1 G U) = 1 :=
  mk_eq_mk_iff.2 (IsContinuousCohomologous.of_eqOn fun _ _ _ _ ↦ _root_.map_one φ)

/-- Coefficient pushforward along `MonoidHom.id G` is the identity on `TopologicalCechH1 G U`. -/
@[simp, grind =]
theorem map_id (x : TopologicalCechH1 G U) : map (MonoidHom.id G) continuous_id x = x :=
  ind (fun _ _ ↦ rfl) x

/-- Covariant functoriality `(ψ.comp φ)_* = ψ_* ∘ φ_*` for `TopologicalCechH1.map`. -/
@[simp, grind =]
theorem map_comp (φ : G →* H) (hφ : Continuous φ) (ψ : H →* K) (hψ : Continuous ψ)
    (x : TopologicalCechH1 G U) :
    map ψ hψ (map φ hφ x) = map (ψ.comp φ) (hψ.comp hφ) x :=
  ind (fun _ _ ↦ rfl) x

end Functoriality

end TopologicalCechH1

end CocycleDefs

end TauCeti
