module

public import PaperLib.Optimization.Convex.ConvexBifunction.UpperAdd
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution

/-!
# Rockafellar Convex Bifunctions, Inf-Multiplication, and Structural Morphisms

A Rockafellar convex bifunction $F : U \nrightarrow X$ over real modules $U$ and $X$ is an
extended-real function $F : U \times X \to \overline{\mathbb{R}}$ with convex real epigraph in
$(U \times X) \times \mathbb{R}$. Representing parameterized convex programs as convex bifunctions
allows sequential composition by inf-multiplication (`PaperLib.Optimization.ConvexBifunction.comp`),
parallel direct-sum composition (`PaperLib.Optimization.ConvexBifunction.prodSum`),
linear-equivalence transport (`PaperLib.Optimization.ConvexBifunction.congr`), and embeddings of
linear maps (`PaperLib.Optimization.ConvexBifunction.ofLinear`), affine maps
(`PaperLib.Optimization.ConvexBifunction.ofAffine`), convex relations
(`PaperLib.Optimization.ConvexBifunction.ofConvexRel`), and constrained convex programs
(`PaperLib.Optimization.ConvexBifunction.ofConvexProgram`), together with Frobenius wiring
operators (`PaperLib.Optimization.ConvexBifunction.duplicate`,
`PaperLib.Optimization.ConvexBifunction.merge`, `PaperLib.Optimization.ConvexBifunction.swap`).

Because `PaperLib.Optimization.ConvexBifunction.comp` and
`PaperLib.Optimization.ConvexBifunction.prodSum` use Moreau's upper addition
`PaperLib.EReal.upperAdd` (`⊤` absorbing `⊥`), all categorical identity, associativity, and
interchange laws hold unconditionally without finiteness or lower-boundedness hypotheses.

## Main definitions

- `PaperLib.Optimization.ConvexBifunction`, `PaperLib.Optimization.ConvexBifunction.const`,
  `PaperLib.Optimization.ConvexBifunction.upperAdd`, `PaperLib.Optimization.ConvexBifunction.id`,
  `PaperLib.Optimization.ConvexBifunction.comp`, `PaperLib.Optimization.ConvexBifunction.prodSum`,
  `PaperLib.Optimization.ConvexBifunction.congr`.
- `PaperLib.Optimization.ConvexBifunction.ofLinear`,
  `PaperLib.Optimization.ConvexBifunction.ofAffine`,
  `PaperLib.Optimization.ConvexBifunction.ofConvexRel`,
  `PaperLib.Optimization.ConvexBifunction.programFeasibleSet`,
  `PaperLib.Optimization.ConvexBifunction.ofConvexProgram`.
- `PaperLib.Optimization.ConvexBifunction.duplicate`,
  `PaperLib.Optimization.ConvexBifunction.merge`, `PaperLib.Optimization.ConvexBifunction.swap`.

## Main results

- `PaperLib.Optimization.ConvexBifunction.comp_id`,
  `PaperLib.Optimization.ConvexBifunction.id_comp`,
  `PaperLib.Optimization.ConvexBifunction.comp_assoc`,
  `PaperLib.Optimization.ConvexBifunction.congr_comp`,
  `PaperLib.Optimization.ConvexBifunction.prodSum_id`,
  `PaperLib.Optimization.ConvexBifunction.prodSum_comp`.
- `PaperLib.Optimization.ConvexBifunction.ofLinear_id`,
  `PaperLib.Optimization.ConvexBifunction.ofLinear_comp`,
  `PaperLib.Optimization.ConvexBifunction.ofLinear_equiv_comp`,
  `PaperLib.Optimization.ConvexBifunction.comp_ofLinear_equiv`,
  `PaperLib.Optimization.ConvexBifunction.ofAffine_id`,
  `PaperLib.Optimization.ConvexBifunction.ofAffine_comp`,
  `PaperLib.Optimization.ConvexBifunction.ofAffine_toLinearMap`.
- `PaperLib.Optimization.ConvexBifunction.convex_relComp`,
  `PaperLib.Optimization.ConvexBifunction.convex_iff_eq_ofConvexRel`,
  `PaperLib.Optimization.ConvexBifunction.ofConvexRel_comp`,
  `PaperLib.Optimization.ConvexBifunction.iInf_ofConvexProgram`.
- `PaperLib.Optimization.ConvexBifunction.merge_comp_duplicate`,
  `PaperLib.Optimization.ConvexBifunction.swap_comp_duplicate`,
  `PaperLib.Optimization.ConvexBifunction.merge_comp_swap`,
  `PaperLib.Optimization.ConvexBifunction.duplicate_coassoc`,
  `PaperLib.Optimization.ConvexBifunction.merge_assoc`,
  `PaperLib.Optimization.ConvexBifunction.frobenius_left`,
  `PaperLib.Optimization.ConvexBifunction.frobenius_right`.

## References

- R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970.
  `doi:10.1515/9781400873173`
- R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Springer-Verlag, Berlin, 1998.
  `doi:10.1007/978-3-642-02431-3`
- R. T. Rockafellar, "Directionally Lipschitzian Functions and Subdifferential Calculus",
  *Proceedings of the London Mathematical Society* (1979). `doi:10.1112/plms/s3-39.2.331`
- A. D. Ioffe, "Metric regularity and subdifferential calculus", *Russian Mathematical Surveys*
  (2000). `doi:10.1070/rm2000v055n03abeh000292`
-/

public section

namespace PaperLib.Optimization

/-- A Rockafellar convex bifunction `F : U ⇸ X` over real modules `U` and `X` is an
extended-real function `U × X → EReal` whose real epigraph `{((u, x), t) | F (u, x) ≤ t}` is
convex in `(U × X) × ℝ`. -/
@[ext]
structure ConvexBifunction (U X : Type*) [AddCommMonoid U] [Module ℝ U]
    [AddCommMonoid X] [Module ℝ X] where
  /-- Underlying extended-real function on `U × X`. -/
  toFun : U × X → EReal
  /-- Joint epigraphical convexity of `toFun` on `U × X`. -/
  convex_epigraph : Convex ℝ {p : (U × X) × ℝ | toFun p.1 ≤ (p.2 : EReal)}

namespace ConvexBifunction

section Coercion

variable {U X : Type*} [AddCommMonoid U] [Module ℝ U] [AddCommMonoid X] [Module ℝ X]

instance : FunLike (ConvexBifunction U X) (U × X) EReal where
  coe F := F.toFun
  coe_injective F G h := by cases F; cases G; congr

/-- Extensionality for convex bifunctions via pointwise function equality. -/
@[ext]
theorem ext' {F G : ConvexBifunction U X} (h : ∀ p, F p = G p) : F = G :=
  DFunLike.ext F G h

/-- Coercing `F.toFun` agrees with the `FunLike` coercion. -/
@[simp]
theorem toFun_eq_coe (F : ConvexBifunction U X) : F.toFun = F := (rfl)

/-- Pointwise evaluation of a constructed convex bifunction. -/
@[simp]
theorem mk_apply (f : U × X → EReal)
    (hf : Convex ℝ {p : (U × X) × ℝ | f p.1 ≤ (p.2 : EReal)}) (p : U × X) :
    (⟨f, hf⟩ : ConvexBifunction U X) p = f p := (rfl)

end Coercion

private lemma convex_epigraph_comp_linearMap {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {f : F → EReal}
    (hf : Convex ℝ {p : F × ℝ | f p.1 ≤ (p.2 : EReal)}) (L : E →ₗ[ℝ] F) :
    Convex ℝ {p : E × ℝ | f (L p.1) ≤ (p.2 : EReal)} := by
  have heq : {p : E × ℝ | f (L p.1) ≤ (p.2 : EReal)} =
      (L.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) ⁻¹' {p : F × ℝ | f p.1 ≤ (p.2 : EReal)} := by
    ext ⟨x, r⟩; simp
  rw [heq]
  exact hf.linear_preimage _

private lemma affineMap_combo {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (f : X →ᵃ[ℝ] Y) {x₁ x₂ : X} {a b : ℝ} (hab : a + b = 1) :
    f (a • x₁ + b • x₂) = a • f x₁ + b • f x₂ := by
  have ha : a = 1 - b := eq_sub_of_add_eq hab
  subst ha
  rw [← AffineMap.lineMap_apply_module, f.apply_lineMap, AffineMap.lineMap_apply_module]

private lemma ite_zero_top_congr {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q}
    (h : P ↔ Q) :
    (@ite EReal P dP 0 ⊤) = (@ite EReal Q dQ 0 ⊤) := by
  by_cases hP : P
  · simp [hP, h.mp hP]
  · simp [hP, mt h.mpr hP]

private lemma upperAdd_ite_zero_top (P Q : Prop)
    {dP : Decidable P} {dQ : Decidable Q} :
    EReal.upperAdd (@ite EReal P dP 0 ⊤) (@ite EReal Q dQ 0 ⊤) =
      by classical exact if P ∧ Q then (0 : EReal) else ⊤ := by
  classical
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma iInf_ite_zero_top_eq {α : Type*} (P : α → Prop)
    {dP : ∀ y, Decidable (P y)} :
    (⨅ y : α, @ite EReal (P y) (dP y) 0 ⊤) =
      by classical exact if ∃ y, P y then (0 : EReal) else ⊤ := by
  classical
  by_cases h : ∃ y, P y
  · simp only [h, ↓reduceIte]
    rcases h with ⟨y₀, hy₀⟩
    refine le_antisymm ?_ (le_iInf fun y ↦ ?_)
    · simpa [hy₀] using iInf_le (fun y ↦ @ite EReal (P y) (dP y) 0 ⊤) y₀
    · by_cases hP : P y <;> simp [hP]
  · simp only [h, ↓reduceIte]
    refine eq_top_iff.mpr (le_iInf fun y ↦ ?_)
    have hnot : ¬P y := fun hy ↦ h ⟨y, hy⟩
    simp [hnot]

/-! ### Identity, constants, upper addition, composition, product, and transport -/

section Id

/-- The identity convex bifunction on `X`: `0` on the diagonal `(x, x)` and `⊤` off it. -/
noncomputable def id (X : Type*) [AddCommMonoid X] [Module ℝ X] : ConvexBifunction X X where
  toFun := fun p ↦ VariationalAnalysis.charIndicator (Set.range fun x : X ↦ (x, x)) p
  convex_epigraph := by
    refine VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr ?_
    have hrange : Set.range (fun x : X ↦ (x, x)) =
        LinearMap.range ((LinearMap.id : X →ₗ[ℝ] X).prod LinearMap.id) := by
      ext ⟨x₁, x₂⟩
      simp [LinearMap.mem_range, eq_comm]
    rw [hrange]
    exact (LinearMap.range _).convex

/-- Definitional unfolding of `ConvexBifunction.id`. -/
theorem id_def (X : Type*) [AddCommMonoid X] [Module ℝ X] :
    ⇑(ConvexBifunction.id X) =
      fun p ↦ VariationalAnalysis.charIndicator (Set.range fun x : X ↦ (x, x)) p := (rfl)

/-- Pointwise evaluation of the identity convex bifunction. -/
@[grind =] theorem id_apply {X : Type*} [AddCommMonoid X] [Module ℝ X] (p : X × X) :
    ConvexBifunction.id X p = by classical exact if p.1 = p.2 then (0 : EReal) else ⊤ := by
  classical
  by_cases h : p.1 = p.2
  · have hmem : p ∈ Set.range (fun x : X ↦ (x, x)) := ⟨p.1, Prod.ext rfl h⟩
    simp [id_def, hmem, h]
  · have hnot : p ∉ Set.range (fun x : X ↦ (x, x)) := by
      rintro ⟨x, hx⟩
      exact h ((Prod.mk.inj hx).1.symm.trans (Prod.mk.inj hx).2)
    simp [id_def, hnot, h]

/-- On the diagonal `(x, x)`, `ConvexBifunction.id X` evaluates to `0`. -/
@[simp, grind =] theorem id_apply_self {X : Type*} [AddCommMonoid X] [Module ℝ X] (x : X) :
    ConvexBifunction.id X (x, x) = 0 := by
  simp [id_apply]

/-- Off the diagonal (`x ≠ y`), `ConvexBifunction.id X` evaluates to `⊤`. -/
@[simp, grind =] theorem id_apply_of_ne {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {x y : X} (h : x ≠ y) : ConvexBifunction.id X (x, y) = ⊤ := by
  simp [id_apply, h]

end Id

section CoreOps

variable {U V X Y Z U' X' Y' V' : Type*}
  [AddCommMonoid U] [Module ℝ U] [AddCommMonoid V] [Module ℝ V]
  [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]
  [AddCommMonoid Z] [Module ℝ Z] [AddCommMonoid U'] [Module ℝ U']
  [AddCommMonoid X'] [Module ℝ X'] [AddCommMonoid Y'] [Module ℝ Y']
  [AddCommMonoid V'] [Module ℝ V']

/-- The constant convex bifunction on `U × X` taking the value `c : EReal` everywhere. -/
def const (c : EReal) : ConvexBifunction U X where
  toFun := fun _ ↦ c
  convex_epigraph := by
    induction c with
    | bot =>
      convert convex_univ using 1
      ext p; simp
    | coe r =>
      convert (convex_Ici r).linear_preimage (LinearMap.snd ℝ (U × X) ℝ) using 1
      ext p; simp
    | top =>
      convert convex_empty using 1
      ext p; simp

/-- Definitional unfolding of `ConvexBifunction.const`. -/
theorem const_def (c : EReal) : ⇑(const c : ConvexBifunction U X) = fun _ ↦ c := (rfl)

/-- Pointwise evaluation of a constant convex bifunction. -/
@[simp, grind =] theorem const_apply (c : EReal) (p : U × X) :
    (const c : ConvexBifunction U X) p = c := (rfl)

/-- Pointwise Moreau upper addition of two convex bifunctions on `U × X`. -/
noncomputable def upperAdd (F G : ConvexBifunction U X) : ConvexBifunction U X where
  toFun := fun p ↦ EReal.upperAdd (F p) (G p)
  convex_epigraph := EReal.convex_epigraph_upperAdd F.convex_epigraph G.convex_epigraph

/-- Definitional unfolding of `ConvexBifunction.upperAdd`. -/
theorem upperAdd_def (F G : ConvexBifunction U X) :
    ⇑(F.upperAdd G) = fun p ↦ EReal.upperAdd (F p) (G p) := (rfl)

/-- Pointwise evaluation of the upper sum of two convex bifunctions. -/
@[simp, grind =] theorem upperAdd_apply (F G : ConvexBifunction U X) (p : U × X) :
    (F.upperAdd G) p = EReal.upperAdd (F p) (G p) := (rfl)

/-- Upper addition of convex bifunctions is commutative. -/
theorem upperAdd_comm (F G : ConvexBifunction U X) : F.upperAdd G = G.upperAdd F := by
  ext p; simp [EReal.upperAdd_comm]

/-- Upper addition of convex bifunctions is associative. -/
theorem upperAdd_assoc (F G H : ConvexBifunction U X) :
    (F.upperAdd G).upperAdd H = F.upperAdd (G.upperAdd H) := by
  ext p; simp [EReal.upperAdd_assoc]

/-- The zero constant bifunction is a left identity for upper addition. -/
@[simp] theorem const_zero_upperAdd (F : ConvexBifunction U X) :
    (const 0 : ConvexBifunction U X).upperAdd F = F := by
  ext p; simp

/-- The zero constant bifunction is a right identity for upper addition. -/
@[simp] theorem upperAdd_const_zero (F : ConvexBifunction U X) :
    F.upperAdd (const 0 : ConvexBifunction U X) = F := by
  ext p; simp

/-- The `⊤` constant bifunction is a left absorber for upper addition. -/
@[simp] theorem const_top_upperAdd (F : ConvexBifunction U X) :
    (const ⊤ : ConvexBifunction U X).upperAdd F = const ⊤ := by
  ext p; simp

/-- The `⊤` constant bifunction is a right absorber for upper addition. -/
@[simp] theorem upperAdd_const_top (F : ConvexBifunction U X) :
    F.upperAdd (const ⊤ : ConvexBifunction U X) = const ⊤ := by
  ext p; simp

/-- **Inf-multiplication (composition)** of convex bifunctions:
`(G.comp F) (u, y) = ⨅ x : X, EReal.upperAdd (F (u, x)) (G (x, y))`. -/
noncomputable def comp (G : ConvexBifunction X Y) (F : ConvexBifunction U X) :
    ConvexBifunction U Y where
  toFun := fun p ↦ ⨅ x : X, EReal.upperAdd (F (p.1, x)) (G (x, p.2))
  convex_epigraph := by
    let L₁ : (U × Y) × X →ₗ[ℝ] U × X :=
      { toFun := fun q ↦ (q.1.1, q.2)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let L₂ : (U × Y) × X →ₗ[ℝ] X × Y :=
      { toFun := fun q ↦ (q.2, q.1.2)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have h₁ : Convex ℝ {p : ((U × Y) × X) × ℝ | F (p.1.1.1, p.1.2) ≤ (p.2 : EReal)} :=
      convex_epigraph_comp_linearMap F.convex_epigraph L₁
    have h₂ : Convex ℝ {p : ((U × Y) × X) × ℝ | G (p.1.2, p.1.1.2) ≤ (p.2 : EReal)} :=
      convex_epigraph_comp_linearMap G.convex_epigraph L₂
    exact EReal.convex_epigraph_iInf_snd
      (H := fun q : (U × Y) × X ↦ EReal.upperAdd (F (q.1.1, q.2)) (G (q.2, q.1.2)))
      (EReal.convex_epigraph_upperAdd
        (f := fun q : (U × Y) × X ↦ F (q.1.1, q.2))
        (g := fun q : (U × Y) × X ↦ G (q.2, q.1.2)) h₁ h₂)

/-- Definitional unfolding of `ConvexBifunction.comp`. -/
theorem comp_def (G : ConvexBifunction X Y) (F : ConvexBifunction U X) :
    ⇑(G.comp F) = fun p ↦ ⨅ x : X, EReal.upperAdd (F (p.1, x)) (G (x, p.2)) := (rfl)

/-- Pointwise evaluation of inf-multiplication composition. -/
@[simp, grind =] theorem comp_apply (G : ConvexBifunction X Y) (F : ConvexBifunction U X)
    (u : U) (y : Y) :
    (G.comp F) (u, y) = ⨅ x : X, EReal.upperAdd (F (u, x)) (G (x, y)) := (rfl)

/-- Unconditional right identity law for inf-multiplication: `F.comp (id U) = F`. -/
@[simp] theorem comp_id (F : ConvexBifunction U X) :
    F.comp (ConvexBifunction.id U) = F := by
  ext ⟨u, x⟩
  rw [comp_apply]
  refine le_antisymm ?_ (le_iInf fun u' ↦ ?_)
  · simpa using iInf_le (fun u' ↦ EReal.upperAdd (ConvexBifunction.id U (u, u')) (F (u', x))) u
  · by_cases h : u = u'
    · subst h; simp
    · simp [h]

/-- Unconditional left identity law for inf-multiplication: `(id X).comp F = F`. -/
@[simp] theorem id_comp (F : ConvexBifunction U X) :
    (ConvexBifunction.id X).comp F = F := by
  ext ⟨u, x⟩
  rw [comp_apply]
  refine le_antisymm ?_ (le_iInf fun x' ↦ ?_)
  · simpa using iInf_le (fun x' ↦ EReal.upperAdd (F (u, x')) (ConvexBifunction.id X (x', x))) x
  · by_cases h : x' = x
    · subst h; simp
    · simp [h]

/-- Unconditional associativity of inf-multiplication: `(H.comp G).comp F = H.comp (G.comp F)`. -/
theorem comp_assoc (H : ConvexBifunction Y Z) (G : ConvexBifunction X Y)
    (F : ConvexBifunction U X) :
    (H.comp G).comp F = H.comp (G.comp F) := by
  ext ⟨u, z⟩
  simp only [comp_apply]
  simp_rw [EReal.upperAdd_iInf, EReal.iInf_upperAdd]
  rw [iInf_comm]
  refine iInf_congr fun y ↦ iInf_congr fun x ↦ ?_
  exact (EReal.upperAdd_assoc (F (u, x)) (G (x, y)) (H (y, z))).symm

/-- **Parallel (direct-sum) product** of convex bifunctions:
`(F.prodSum G) ((u, v), (x, y)) = EReal.upperAdd (F (u, x)) (G (v, y))`. -/
noncomputable def prodSum (F : ConvexBifunction U X) (G : ConvexBifunction V Y) :
    ConvexBifunction (U × V) (X × Y) where
  toFun := fun p ↦ EReal.upperAdd (F (p.1.1, p.2.1)) (G (p.1.2, p.2.2))
  convex_epigraph := by
    let L₁ : (U × V) × (X × Y) →ₗ[ℝ] U × X :=
      { toFun := fun p ↦ (p.1.1, p.2.1)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let L₂ : (U × V) × (X × Y) →ₗ[ℝ] V × Y :=
      { toFun := fun p ↦ (p.1.2, p.2.2)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have h₁ : Convex ℝ {p : ((U × V) × (X × Y)) × ℝ | F (p.1.1.1, p.1.2.1) ≤ (p.2 : EReal)} :=
      convex_epigraph_comp_linearMap F.convex_epigraph L₁
    have h₂ : Convex ℝ {p : ((U × V) × (X × Y)) × ℝ | G (p.1.1.2, p.1.2.2) ≤ (p.2 : EReal)} :=
      convex_epigraph_comp_linearMap G.convex_epigraph L₂
    exact EReal.convex_epigraph_upperAdd
      (f := fun p : (U × V) × (X × Y) ↦ F (p.1.1, p.2.1))
      (g := fun p : (U × V) × (X × Y) ↦ G (p.1.2, p.2.2)) h₁ h₂

/-- Definitional unfolding of `ConvexBifunction.prodSum`. -/
theorem prodSum_def (F : ConvexBifunction U X) (G : ConvexBifunction V Y) :
    ⇑(F.prodSum G) = fun p ↦ EReal.upperAdd (F (p.1.1, p.2.1)) (G (p.1.2, p.2.2)) := (rfl)

/-- Pointwise evaluation of the parallel direct-sum product of two convex bifunctions. -/
@[simp, grind =] theorem prodSum_apply (F : ConvexBifunction U X) (G : ConvexBifunction V Y)
    (u : U × V) (x : X × Y) :
    (F.prodSum G) (u, x) = EReal.upperAdd (F (u.1, x.1)) (G (u.2, x.2)) := (rfl)

/-- The parallel direct-sum product of identity bifunctions is the identity on the product. -/
@[simp] theorem prodSum_id :
    (ConvexBifunction.id X).prodSum (ConvexBifunction.id Y) = ConvexBifunction.id (X × Y) := by
  classical
  ext ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩
  rw [prodSum_apply, id_apply, id_apply, id_apply, upperAdd_ite_zero_top]
  apply ite_zero_top_congr
  simp [Prod.ext_iff]

/-- **Interchange law**: parallel direct-sum product distributes over sequential composition. -/
theorem prodSum_comp {U₁ X₁ Y₁ U₂ X₂ Y₂ : Type*}
    [AddCommMonoid U₁] [Module ℝ U₁] [AddCommMonoid X₁] [Module ℝ X₁]
    [AddCommMonoid Y₁] [Module ℝ Y₁] [AddCommMonoid U₂] [Module ℝ U₂]
    [AddCommMonoid X₂] [Module ℝ X₂] [AddCommMonoid Y₂] [Module ℝ Y₂]
    (F₂ : ConvexBifunction X₁ Y₁) (F₁ : ConvexBifunction U₁ X₁)
    (G₂ : ConvexBifunction X₂ Y₂) (G₁ : ConvexBifunction U₂ X₂) :
    (F₂.comp F₁).prodSum (G₂.comp G₁) = (F₂.prodSum G₂).comp (F₁.prodSum G₁) := by
  ext ⟨⟨u₁, u₂⟩, ⟨y₁, y₂⟩⟩
  simp only [prodSum_apply, comp_apply, EReal.upperAdd_iInf_upperAdd]
  rw [iInf_prod]
  refine iInf_congr fun x₁ ↦ iInf_congr fun x₂ ↦ ?_
  rw [EReal.upperAdd_assoc, EReal.upperAdd_left_comm (F₂ (x₁, y₁)), ← EReal.upperAdd_assoc]

/-- Transport of a convex bifunction along linear equivalences on both argument spaces. -/
def congr (eU : U ≃ₗ[ℝ] U') (eX : X ≃ₗ[ℝ] X') (F : ConvexBifunction U X) :
    ConvexBifunction U' X' where
  toFun := fun p ↦ F (eU.symm p.1, eX.symm p.2)
  convex_epigraph := convex_epigraph_comp_linearMap F.convex_epigraph
    (eU.symm.toLinearMap.prodMap eX.symm.toLinearMap)

/-- Definitional unfolding of `ConvexBifunction.congr`. -/
theorem congr_def (eU : U ≃ₗ[ℝ] U') (eX : X ≃ₗ[ℝ] X') (F : ConvexBifunction U X) :
    ⇑(F.congr eU eX) = fun p ↦ F (eU.symm p.1, eX.symm p.2) := (rfl)

/-- Pointwise evaluation of a linear-equivalence transported convex bifunction. -/
@[simp, grind =] theorem congr_apply (eU : U ≃ₗ[ℝ] U') (eX : X ≃ₗ[ℝ] X')
    (F : ConvexBifunction U X) (u' : U') (x' : X') :
    (F.congr eU eX) (u', x') = F (eU.symm u', eX.symm x') := (rfl)

/-- Transport along identity linear equivalences is the identity operation. -/
@[simp] theorem congr_refl (F : ConvexBifunction U X) :
    F.congr (LinearEquiv.refl ℝ U) (LinearEquiv.refl ℝ X) = F := by
  ext ⟨u, x⟩; simp

/-- Transport composes covariantly along composed linear equivalences. -/
theorem congr_trans {U'' X'' : Type*} [AddCommMonoid U''] [Module ℝ U'']
    [AddCommMonoid X''] [Module ℝ X'']
    (eU₁ : U ≃ₗ[ℝ] U') (eU₂ : U' ≃ₗ[ℝ] U'')
    (eX₁ : X ≃ₗ[ℝ] X') (eX₂ : X' ≃ₗ[ℝ] X'') (F : ConvexBifunction U X) :
    (F.congr eU₁ eX₁).congr eU₂ eX₂ = F.congr (eU₁.trans eU₂) (eX₁.trans eX₂) := by
  ext ⟨u'', x''⟩; simp

/-- Transporting an identity bifunction along matching linear equivalences yields the identity. -/
@[simp] theorem congr_id (eU : U ≃ₗ[ℝ] U') :
    (ConvexBifunction.id U).congr eU eU = ConvexBifunction.id U' := by
  classical
  ext ⟨u₁', u₂'⟩
  rw [congr_apply, id_apply, id_apply]
  exact ite_zero_top_congr eU.symm.injective.eq_iff

/-- Transport commutes with inf-multiplication composition. -/
theorem congr_comp (eU : U ≃ₗ[ℝ] U') (eX : X ≃ₗ[ℝ] X') (eY : Y ≃ₗ[ℝ] Y')
    (G : ConvexBifunction X Y) (F : ConvexBifunction U X) :
    (G.congr eX eY).comp (F.congr eU eX) = (G.comp F).congr eU eY := by
  ext ⟨u', y'⟩
  simp only [comp_apply, congr_apply]
  rw [← eX.symm.toEquiv.iInf_comp]
  rfl

/-- Transport commutes with parallel direct-sum product. -/
theorem congr_prodSum (eU : U ≃ₗ[ℝ] U') (eV : V ≃ₗ[ℝ] V')
    (eX : X ≃ₗ[ℝ] X') (eY : Y ≃ₗ[ℝ] Y')
    (F : ConvexBifunction U X) (G : ConvexBifunction V Y) :
    (F.congr eU eX).prodSum (G.congr eV eY) =
      (F.prodSum G).congr (eU.prodCongr eV) (eX.prodCongr eY) := by
  ext ⟨⟨u', v'⟩, ⟨x', y'⟩⟩
  simp

end CoreOps

/-! ### Linear, affine, and convex-relational embeddings -/

section LinearAndRelationalEmbeddings

variable {X Y Z W : Type*} [AddCommMonoid X] [Module ℝ X]
  [AddCommMonoid Y] [Module ℝ Y] [AddCommMonoid Z] [Module ℝ Z]
  [AddCommMonoid W] [Module ℝ W]

/-- The indicator convex bifunction of a linear map `A : X →ₗ[ℝ] Y`, taking `0` when `y = A x`
and `⊤` otherwise. -/
noncomputable def ofLinear (A : X →ₗ[ℝ] Y) : ConvexBifunction X Y where
  toFun := fun p ↦ VariationalAnalysis.charIndicator (Set.range fun x : X ↦ (x, A x)) p
  convex_epigraph := by
    refine VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr ?_
    have hrange : Set.range (fun x : X ↦ (x, A x)) =
        LinearMap.range ((LinearMap.id : X →ₗ[ℝ] X).prod A) := by
      ext ⟨x, y⟩
      simp [LinearMap.mem_range, eq_comm]
    rw [hrange]
    exact (LinearMap.range _).convex

/-- Definitional unfolding of `ConvexBifunction.ofLinear`. -/
theorem ofLinear_def (A : X →ₗ[ℝ] Y) :
    ⇑(ofLinear A) =
      fun p ↦ VariationalAnalysis.charIndicator (Set.range fun x : X ↦ (x, A x)) p := (rfl)

/-- Pointwise evaluation of the indicator convex bifunction of a linear map. -/
@[grind =] theorem ofLinear_apply (A : X →ₗ[ℝ] Y) (x : X) (y : Y) :
    ofLinear A (x, y) = by classical exact if y = A x then (0 : EReal) else ⊤ := by
  classical
  by_cases h : y = A x
  · have hmem : (x, y) ∈ Set.range (fun z : X ↦ (z, A z)) := ⟨x, Prod.ext rfl h.symm⟩
    rw [ofLinear_def]; dsimp only
    rw [VariationalAnalysis.charIndicator_of_mem hmem]
    simp [h]
  · have hnot : (x, y) ∉ Set.range (fun z : X ↦ (z, A z)) := by
      rintro ⟨z, hz⟩
      exact h ((Prod.mk.inj hz).2.symm.trans (congrArg A (Prod.mk.inj hz).1))
    rw [ofLinear_def]; dsimp only
    rw [VariationalAnalysis.charIndicator_of_notMem hnot]
    simp [h]

/-- At `(x, A x)`, `ofLinear A` evaluates to `0`. -/
@[simp, grind =] theorem ofLinear_apply_self (A : X →ₗ[ℝ] Y) (x : X) :
    ofLinear A (x, A x) = 0 := by
  simp [ofLinear_apply]

/-- When `y ≠ A x`, `ofLinear A (x, y)` evaluates to `⊤`. -/
@[simp, grind =] theorem ofLinear_apply_of_ne (A : X →ₗ[ℝ] Y) {x : X} {y : Y} (h : y ≠ A x) :
    ofLinear A (x, y) = ⊤ := by
  simp [ofLinear_apply, h]

/-- The indicator bifunction of the identity linear map is `ConvexBifunction.id`. -/
@[simp] theorem ofLinear_id :
    ofLinear (LinearMap.id : X →ₗ[ℝ] X) = ConvexBifunction.id X := by
  classical
  ext ⟨x₁, x₂⟩
  rw [ofLinear_apply, id_apply]
  exact ite_zero_top_congr (by simp [eq_comm])

/-- Functoriality of `ofLinear`: composition of linear indicator bifunctions equals the indicator
of the composed linear map. -/
@[simp] theorem ofLinear_comp (B : Y →ₗ[ℝ] Z) (A : X →ₗ[ℝ] Y) :
    (ofLinear B).comp (ofLinear A) = ofLinear (B.comp A) := by
  classical
  ext ⟨x, z⟩
  rw [comp_apply]
  simp_rw [ofLinear_apply, upperAdd_ite_zero_top]
  rw [iInf_ite_zero_top_eq]
  apply ite_zero_top_congr
  exact ⟨fun ⟨y, hy1, hy2⟩ ↦ hy2.trans (congrArg B hy1), fun hz ↦ ⟨A x, rfl, hz⟩⟩

/-- The parallel direct-sum product of linear indicator bifunctions equals the indicator of the
product linear map. -/
theorem ofLinear_prodMap (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] W) :
    (ofLinear A).prodSum (ofLinear B) = ofLinear (A.prodMap B) := by
  classical
  ext ⟨⟨x, z⟩, ⟨y, w⟩⟩
  rw [prodSum_apply, ofLinear_apply, ofLinear_apply, ofLinear_apply, upperAdd_ite_zero_top]
  apply ite_zero_top_congr
  simp [Prod.ext_iff]

/-- Post-composing a convex bifunction with the indicator of a linear equivalence evaluates by
pulling back the codomain argument along the inverse equivalence. -/
@[simp] theorem ofLinear_equiv_comp {U : Type*} [AddCommMonoid U] [Module ℝ U]
    (e : Y ≃ₗ[ℝ] Z) (F : ConvexBifunction U Y) :
    (ofLinear e.toLinearMap).comp F = F.congr (LinearEquiv.refl ℝ U) e := by
  ext ⟨u, z⟩
  rw [comp_apply, congr_apply, LinearEquiv.refl_symm, LinearEquiv.refl_apply]
  have h0 : ofLinear e.toLinearMap (e.symm z, z) = 0 := by
    rw [ofLinear_apply]; simp
  refine le_antisymm ?_ (le_iInf fun y ↦ ?_)
  · have hle := iInf_le (fun y ↦ EReal.upperAdd (F (u, y)) (ofLinear e.toLinearMap (y, z)))
      (e.symm z)
    rwa [h0, EReal.upperAdd_zero] at hle
  · by_cases hy : z = e y
    · have hy' : y = e.symm z := by rw [hy, e.symm_apply_apply]
      subst hy'; simp [h0]
    · simp [hy]

/-- Pre-composing a convex bifunction with the indicator of a linear equivalence evaluates by
pushing forward the domain argument along the equivalence. -/
@[simp] theorem comp_ofLinear_equiv (e : X ≃ₗ[ℝ] Y) (G : ConvexBifunction Y Z) :
    G.comp (ofLinear e.toLinearMap) = G.congr e.symm (LinearEquiv.refl ℝ Z) := by
  ext ⟨x, z⟩
  rw [comp_apply, congr_apply, LinearEquiv.symm_symm, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply]
  have h0 : ofLinear e.toLinearMap (x, e x) = 0 := ofLinear_apply_self e.toLinearMap x
  refine le_antisymm ?_ (le_iInf fun y ↦ ?_)
  · have hle := iInf_le (fun y ↦ EReal.upperAdd (ofLinear e.toLinearMap (x, y)) (G (y, z))) (e x)
    rwa [h0, EReal.zero_upperAdd] at hle
  · by_cases hy : y = e x
    · subst hy; simp [h0]
    · simp [hy]

/-- Relational composition of two convex relations `R ⊆ X × Y` and `S ⊆ Y × Z` is convex in
`X × Z`. -/
theorem convex_relComp {R : Set (X × Y)} {S : Set (Y × Z)}
    (hR : Convex ℝ R) (hS : Convex ℝ S) :
    Convex ℝ {p : X × Z | ∃ y : Y, (p.1, y) ∈ R ∧ (y, p.2) ∈ S} := by
  rintro ⟨x₁, z₁⟩ ⟨y₁, hy₁R, hy₁S⟩ ⟨x₂, z₂⟩ ⟨y₂, hy₂R, hy₂S⟩ a b ha hb hab
  exact ⟨a • y₁ + b • y₂, hR hy₁R hy₂R ha hb hab, hS hy₁S hy₂S ha hb hab⟩

/-- The characteristic indicator bifunction of a convex relation `R ⊆ X × Y`. -/
noncomputable def ofConvexRel {R : Set (X × Y)} (hR : Convex ℝ R) : ConvexBifunction X Y where
  toFun := fun p ↦ VariationalAnalysis.charIndicator R p
  convex_epigraph := VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr hR

/-- Definitional unfolding of `ConvexBifunction.ofConvexRel`. -/
theorem ofConvexRel_def {R : Set (X × Y)} (hR : Convex ℝ R) :
    ⇑(ofConvexRel hR) = VariationalAnalysis.charIndicator R := (rfl)

/-- Pointwise evaluation of the characteristic indicator bifunction of a convex relation. -/
@[simp, grind =] theorem ofConvexRel_apply {R : Set (X × Y)} (hR : Convex ℝ R) (p : X × Y) :
    ofConvexRel hR p = VariationalAnalysis.charIndicator R p := (rfl)

/-- On any pair inside `R`, `ofConvexRel hR` evaluates to `0`. -/
theorem ofConvexRel_of_mem {R : Set (X × Y)} (hR : Convex ℝ R) {p : X × Y} (hp : p ∈ R) :
    ofConvexRel hR p = 0 := by
  simp [hp]

/-- Outside `R`, `ofConvexRel hR` evaluates to `⊤`. -/
theorem ofConvexRel_of_notMem {R : Set (X × Y)} (hR : Convex ℝ R) {p : X × Y} (hp : p ∉ R) :
    ofConvexRel hR p = ⊤ := by
  simp [hp]

/-- A characteristic indicator `VariationalAnalysis.charIndicator R` induces a convex bifunction
if and only if the relation `R ⊆ X × Y` is convex. -/
theorem convex_iff_eq_ofConvexRel {R : Set (X × Y)} :
    (∃ F : ConvexBifunction X Y, ⇑F = VariationalAnalysis.charIndicator R) ↔ Convex ℝ R := by
  refine ⟨?_, fun hR ↦ ⟨ofConvexRel hR, rfl⟩⟩
  rintro ⟨F, hF⟩
  refine VariationalAnalysis.convex_epigraph_charIndicator_iff.mp ?_
  convert F.convex_epigraph using 2 with p
  rw [← hF]
  rfl

/-- Composition of convex-relation indicator bifunctions equals the indicator of the relational
composition. -/
theorem ofConvexRel_comp {R : Set (X × Y)} {S : Set (Y × Z)}
    (hR : Convex ℝ R) (hS : Convex ℝ S) :
    (ofConvexRel hS).comp (ofConvexRel hR) = ofConvexRel (convex_relComp hR hS) := by
  ext ⟨x, z⟩
  rw [comp_apply, ofConvexRel_apply]
  by_cases h : (x, z) ∈ {p : X × Z | ∃ y : Y, (p.1, y) ∈ R ∧ (y, p.2) ∈ S}
  · rw [VariationalAnalysis.charIndicator_of_mem h]
    rcases h with ⟨y₀, hy₀R, hy₀S⟩
    refine le_antisymm ?_ (le_iInf fun y ↦ ?_)
    · simpa [hy₀R, hy₀S] using
        iInf_le (fun y ↦ EReal.upperAdd (ofConvexRel hR (x, y)) (ofConvexRel hS (y, z))) y₀
    · by_cases hyR : (x, y) ∈ R <;> by_cases hyS : (y, z) ∈ S <;> simp [hyR, hyS]
  · rw [VariationalAnalysis.charIndicator_of_notMem h]
    refine eq_top_iff.mpr (le_iInf fun y ↦ ?_)
    have hnot : ¬((x, y) ∈ R ∧ (y, z) ∈ S) := fun ⟨hyR, hyS⟩ ↦ h ⟨y, hyR, hyS⟩
    rw [not_and_or] at hnot
    rcases hnot with hyR | hyS
    · simp [hyR]
    · simp [hyS]

end LinearAndRelationalEmbeddings

section AffineEmbeddings

variable {X Y Z : Type*} [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]

/-- The indicator convex bifunction of an affine map `f : X →ᵃ[ℝ] Y`, taking `0` when
`y = f x` and `⊤` otherwise. -/
noncomputable def ofAffine (f : X →ᵃ[ℝ] Y) : ConvexBifunction X Y where
  toFun := fun p ↦ VariationalAnalysis.charIndicator (Set.range fun x : X ↦ (x, f x)) p
  convex_epigraph := by
    refine VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr ?_
    rintro ⟨x₁, y₁⟩ ⟨z₁, hz₁⟩ ⟨x₂, y₂⟩ ⟨z₂, hz₂⟩ a b _ _ hab
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hz₂
    refine ⟨a • z₁ + b • z₂, Prod.ext rfl ?_⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk]
    exact affineMap_combo f hab

/-- Definitional unfolding of `ConvexBifunction.ofAffine`. -/
theorem ofAffine_def (f : X →ᵃ[ℝ] Y) :
    ⇑(ofAffine f) =
      fun p ↦ VariationalAnalysis.charIndicator (Set.range fun x : X ↦ (x, f x)) p := (rfl)

/-- Pointwise evaluation of the indicator convex bifunction of an affine map. -/
@[grind =] theorem ofAffine_apply (f : X →ᵃ[ℝ] Y) (x : X) (y : Y) :
    ofAffine f (x, y) = by classical exact if y = f x then (0 : EReal) else ⊤ := by
  classical
  by_cases h : y = f x
  · have hmem : (x, y) ∈ Set.range (fun z : X ↦ (z, f z)) := ⟨x, Prod.ext rfl h.symm⟩
    rw [ofAffine_def]; dsimp only
    rw [VariationalAnalysis.charIndicator_of_mem hmem]
    simp [h]
  · have hnot : (x, y) ∉ Set.range (fun z : X ↦ (z, f z)) := by
      rintro ⟨z, hz⟩
      exact h ((Prod.mk.inj hz).2.symm.trans (congrArg f (Prod.mk.inj hz).1))
    rw [ofAffine_def]; dsimp only
    rw [VariationalAnalysis.charIndicator_of_notMem hnot]
    simp [h]

/-- At `(x, f x)`, `ofAffine f` evaluates to `0`. -/
@[simp, grind =] theorem ofAffine_apply_self (f : X →ᵃ[ℝ] Y) (x : X) :
    ofAffine f (x, f x) = 0 := by
  simp [ofAffine_apply]

/-- When `y ≠ f x`, `ofAffine f (x, y)` evaluates to `⊤`. -/
@[simp, grind =] theorem ofAffine_apply_of_ne (f : X →ᵃ[ℝ] Y) {x : X} {y : Y} (h : y ≠ f x) :
    ofAffine f (x, y) = ⊤ := by
  simp [ofAffine_apply, h]

/-- The indicator bifunction of the identity affine map is `ConvexBifunction.id`. -/
@[simp] theorem ofAffine_id :
    ofAffine (AffineMap.id ℝ X) = ConvexBifunction.id X := by
  classical
  ext ⟨x₁, x₂⟩
  rw [ofAffine_apply, id_apply]
  exact ite_zero_top_congr (by simp [eq_comm])

/-- Functoriality of `ofAffine`: composition of affine indicator bifunctions equals the indicator
of the composed affine map. -/
@[simp] theorem ofAffine_comp (g : Y →ᵃ[ℝ] Z) (f : X →ᵃ[ℝ] Y) :
    (ofAffine g).comp (ofAffine f) = ofAffine (g.comp f) := by
  classical
  ext ⟨x, z⟩
  rw [comp_apply]
  simp_rw [ofAffine_apply, upperAdd_ite_zero_top]
  rw [iInf_ite_zero_top_eq]
  apply ite_zero_top_congr
  exact ⟨fun ⟨y, hy1, hy2⟩ ↦ hy2.trans (congrArg g hy1), fun hz ↦ ⟨f x, rfl, hz⟩⟩

/-- Embedding a linear map as an affine map agrees with `ofLinear`. -/
@[simp] theorem ofAffine_toLinearMap (A : X →ₗ[ℝ] Y) :
    ofAffine A.toAffineMap = ofLinear A := by
  ext ⟨x, y⟩
  rw [ofAffine_apply, ofLinear_apply]
  rfl

end AffineEmbeddings

/-! ### Parameterized convex programs and Frobenius wiring operators -/

section ConvexPrograms

variable {ι κ X : Type*} [AddCommGroup X] [Module ℝ X]

/-- The perturbed feasible set `{x | (∀ i, fIneq i x ≤ uIneq i) ∧ (∀ j, fEq j x = uEq j)}` of a
parameterized convex program. -/
def programFeasibleSet (fIneq : ι → X → EReal) (fEq : κ → (X →ᵃ[ℝ] ℝ))
    (uIneq : ι → ℝ) (uEq : κ → ℝ) : Set X :=
  {x : X | (∀ i, fIneq i x ≤ (uIneq i : EReal)) ∧ (∀ j, fEq j x = uEq j)}

/-- Definitional unfolding of `ConvexBifunction.programFeasibleSet`. -/
theorem programFeasibleSet_def (fIneq : ι → X → EReal) (fEq : κ → (X →ᵃ[ℝ] ℝ))
    (uIneq : ι → ℝ) (uEq : κ → ℝ) :
    programFeasibleSet fIneq fEq uIneq uEq =
      {x : X | (∀ i, fIneq i x ≤ (uIneq i : EReal)) ∧ (∀ j, fEq j x = uEq j)} := (rfl)

/-- Membership characterization for `ConvexBifunction.programFeasibleSet`. -/
@[grind =] theorem mem_programFeasibleSet_iff
    (fIneq : ι → X → EReal) (fEq : κ → (X →ᵃ[ℝ] ℝ))
    (uIneq : ι → ℝ) (uEq : κ → ℝ) (x : X) :
    x ∈ programFeasibleSet fIneq fEq uIneq uEq ↔
      (∀ i, fIneq i x ≤ (uIneq i : EReal)) ∧ (∀ j, fEq j x = uEq j) := Iff.rfl

/-- **Convex bifunction of a parameterized convex program** with objective `f₀`, convex
inequality constraints `fIneq i x ≤ uIneq i`, and affine equality constraints `fEq j x = uEq j`. -/
noncomputable def ofConvexProgram
    (f₀ : X → EReal) (hf₀ : Convex ℝ {p : X × ℝ | f₀ p.1 ≤ (p.2 : EReal)})
    (fIneq : ι → X → EReal)
    (hfIneq : ∀ i, Convex ℝ {p : X × ℝ | fIneq i p.1 ≤ (p.2 : EReal)})
    (fEq : κ → (X →ᵃ[ℝ] ℝ)) :
    ConvexBifunction ((ι → ℝ) × (κ → ℝ)) X where
  toFun := fun p ↦ EReal.upperAdd (f₀ p.2)
    (VariationalAnalysis.charIndicator (programFeasibleSet fIneq fEq p.1.1 p.1.2) p.2)
  convex_epigraph := by
    let R : Set (((ι → ℝ) × (κ → ℝ)) × X) :=
      {p | (∀ i, fIneq i p.2 ≤ (p.1.1 i : EReal)) ∧ (∀ j, fEq j p.2 = p.1.2 j)}
    have hR : Convex ℝ R := by
      have hR_eq : R = (⋂ i : ι, {p : ((ι → ℝ) × (κ → ℝ)) × X |
          fIneq i p.2 ≤ (p.1.1 i : EReal)}) ∩
          (⋂ j : κ, {p : ((ι → ℝ) × (κ → ℝ)) × X | fEq j p.2 = p.1.2 j}) := by
        ext p
        simp [R]
      rw [hR_eq]
      refine Convex.inter (convex_iInter fun i ↦ ?_) (convex_iInter fun j ↦ ?_)
      · let L : ((ι → ℝ) × (κ → ℝ)) × X →ₗ[ℝ] X × ℝ :=
          { toFun := fun p ↦ (p.2, p.1.1 i)
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
        exact (hfIneq i).linear_preimage L
      · rintro ⟨⟨u₁, v₁⟩, x₁⟩ hx₁ ⟨⟨u₂, v₂⟩, x₂⟩ hx₂ a b _ _ hab
        simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul] at hx₁ hx₂ ⊢
        rw [affineMap_combo (fEq j) hab, hx₁, hx₂, smul_eq_mul, smul_eq_mul]
    have hInd_conv : Convex ℝ {p : (((ι → ℝ) × (κ → ℝ)) × X) × ℝ |
        VariationalAnalysis.charIndicator R p.1 ≤ (p.2 : EReal)} :=
      VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr hR
    have hObj_conv : Convex ℝ {p : (((ι → ℝ) × (κ → ℝ)) × X) × ℝ | f₀ p.1.2 ≤ (p.2 : EReal)} :=
      convex_epigraph_comp_linearMap hf₀ (LinearMap.snd ℝ ((ι → ℝ) × (κ → ℝ)) X)
    have h_eq : ∀ p : ((ι → ℝ) × (κ → ℝ)) × X,
        VariationalAnalysis.charIndicator R p =
          VariationalAnalysis.charIndicator (programFeasibleSet fIneq fEq p.1.1 p.1.2) p.2 := by
      intro ⟨⟨uIneq, uEq⟩, x⟩
      by_cases hx : x ∈ programFeasibleSet fIneq fEq uIneq uEq
      · have hxR : ((uIneq, uEq), x) ∈ R := hx
        rw [VariationalAnalysis.charIndicator_of_mem hx,
          VariationalAnalysis.charIndicator_of_mem hxR]
      · have hxR : ((uIneq, uEq), x) ∉ R := hx
        rw [VariationalAnalysis.charIndicator_of_notMem hx,
          VariationalAnalysis.charIndicator_of_notMem hxR]
    convert EReal.convex_epigraph_upperAdd
      (f := fun p : ((ι → ℝ) × (κ → ℝ)) × X ↦ f₀ p.2)
      (g := fun p : ((ι → ℝ) × (κ → ℝ)) × X ↦ VariationalAnalysis.charIndicator R p)
      hObj_conv hInd_conv using 3 with p
    simp [h_eq p.1]

/-- Definitional unfolding of `ConvexBifunction.ofConvexProgram`. -/
theorem ofConvexProgram_def
    (f₀ : X → EReal) (hf₀ : Convex ℝ {p : X × ℝ | f₀ p.1 ≤ (p.2 : EReal)})
    (fIneq : ι → X → EReal)
    (hfIneq : ∀ i, Convex ℝ {p : X × ℝ | fIneq i p.1 ≤ (p.2 : EReal)})
    (fEq : κ → (X →ᵃ[ℝ] ℝ)) :
    ⇑(ofConvexProgram f₀ hf₀ fIneq hfIneq fEq) =
      fun p ↦ EReal.upperAdd (f₀ p.2)
        (VariationalAnalysis.charIndicator (programFeasibleSet fIneq fEq p.1.1 p.1.2) p.2) :=
  (rfl)

/-- Pointwise evaluation of the convex bifunction associated to a parameterized convex program. -/
@[simp, grind =] theorem ofConvexProgram_apply
    (f₀ : X → EReal) (hf₀ : Convex ℝ {p : X × ℝ | f₀ p.1 ≤ (p.2 : EReal)})
    (fIneq : ι → X → EReal)
    (hfIneq : ∀ i, Convex ℝ {p : X × ℝ | fIneq i p.1 ≤ (p.2 : EReal)})
    (fEq : κ → (X →ᵃ[ℝ] ℝ)) (uIneq : ι → ℝ) (uEq : κ → ℝ) (x : X) :
    ofConvexProgram f₀ hf₀ fIneq hfIneq fEq ((uIneq, uEq), x) =
      EReal.upperAdd (f₀ x)
        (VariationalAnalysis.charIndicator (programFeasibleSet fIneq fEq uIneq uEq) x) := (rfl)

/-- **Exact marginal recovery**: the infimum over `x : X` of `ofConvexProgram` at parameter
`(uIneq, uEq)` equals the constrained infimum of `f₀` over `programFeasibleSet`. -/
theorem iInf_ofConvexProgram
    (f₀ : X → EReal) (hf₀ : Convex ℝ {p : X × ℝ | f₀ p.1 ≤ (p.2 : EReal)})
    (fIneq : ι → X → EReal)
    (hfIneq : ∀ i, Convex ℝ {p : X × ℝ | fIneq i p.1 ≤ (p.2 : EReal)})
    (fEq : κ → (X →ᵃ[ℝ] ℝ)) (uIneq : ι → ℝ) (uEq : κ → ℝ) :
    (⨅ x : X, ofConvexProgram f₀ hf₀ fIneq hfIneq fEq ((uIneq, uEq), x)) =
      ⨅ x ∈ programFeasibleSet fIneq fEq uIneq uEq, f₀ x := by
  refine iInf_congr fun x ↦ ?_
  rw [ofConvexProgram_apply]
  by_cases hx : x ∈ programFeasibleSet fIneq fEq uIneq uEq
  · simp [hx]
  · simp [hx]

end ConvexPrograms

section Frobenius

/-- The duplication (diagonal copy) convex bifunction `X ⇸ X × X`: `0` when `x = x₁ ∧ x = x₂` and
`⊤` otherwise. -/
noncomputable def duplicate (X : Type*) [AddCommMonoid X] [Module ℝ X] :
    ConvexBifunction X (X × X) where
  toFun := fun p ↦ VariationalAnalysis.charIndicator (Set.range fun x : X ↦ (x, (x, x))) p
  convex_epigraph := by
    refine VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr ?_
    have hrange : Set.range (fun x : X ↦ (x, (x, x))) =
        LinearMap.range ((LinearMap.id : X →ₗ[ℝ] X).prod
          ((LinearMap.id : X →ₗ[ℝ] X).prod LinearMap.id)) := by
      ext ⟨x, ⟨x₁, x₂⟩⟩
      simp [LinearMap.mem_range, Prod.ext_iff, eq_comm]
    rw [hrange]
    exact (LinearMap.range _).convex

/-- Definitional unfolding of `ConvexBifunction.duplicate`. -/
theorem duplicate_def (X : Type*) [AddCommMonoid X] [Module ℝ X] :
    ⇑(duplicate X) =
      fun p ↦ VariationalAnalysis.charIndicator (Set.range fun x : X ↦ (x, (x, x))) p := (rfl)

/-- Pointwise evaluation of the duplication convex bifunction. -/
@[grind =] theorem duplicate_apply {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (x : X) (p : X × X) :
    duplicate X (x, p) =
      by classical exact if x = p.1 ∧ x = p.2 then (0 : EReal) else ⊤ := by
  classical
  by_cases h : x = p.1 ∧ x = p.2
  · have hmem : (x, p) ∈ Set.range (fun z : X ↦ (z, (z, z))) :=
      ⟨x, Prod.ext rfl (Prod.ext h.1 h.2)⟩
    rw [duplicate_def]; dsimp only
    rw [VariationalAnalysis.charIndicator_of_mem hmem]
    split_ifs; rfl
  · have hnot : (x, p) ∉ Set.range (fun z : X ↦ (z, (z, z))) := by
      rintro ⟨z, hz⟩
      obtain ⟨hz0, hz12⟩ := Prod.mk.inj hz
      obtain ⟨hz1, hz2⟩ := Prod.mk.inj hz12
      exact h ⟨hz0.symm.trans hz1, hz0.symm.trans hz2⟩
    rw [duplicate_def]; dsimp only
    rw [VariationalAnalysis.charIndicator_of_notMem hnot]
    split_ifs; rfl

/-- The merge (co-diagonal equality constraint) convex bifunction `X × X ⇸ X`: `0` when
`x = x₁ ∧ x = x₂` and `⊤` otherwise. -/
noncomputable def merge (X : Type*) [AddCommMonoid X] [Module ℝ X] :
    ConvexBifunction (X × X) X where
  toFun := fun p ↦ VariationalAnalysis.charIndicator (Set.range fun x : X ↦ ((x, x), x)) p
  convex_epigraph := by
    refine VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr ?_
    have hrange : Set.range (fun x : X ↦ ((x, x), x)) =
        LinearMap.range (((LinearMap.id : X →ₗ[ℝ] X).prod LinearMap.id).prod LinearMap.id) := by
      ext ⟨⟨x₁, x₂⟩, x⟩
      simp [LinearMap.mem_range, Prod.ext_iff, eq_comm]
    rw [hrange]
    exact (LinearMap.range _).convex

/-- Definitional unfolding of `ConvexBifunction.merge`. -/
theorem merge_def (X : Type*) [AddCommMonoid X] [Module ℝ X] :
    ⇑(merge X) =
      fun p ↦ VariationalAnalysis.charIndicator (Set.range fun x : X ↦ ((x, x), x)) p := (rfl)

/-- Pointwise evaluation of the merge convex bifunction. -/
@[grind =] theorem merge_apply {X : Type*} [AddCommMonoid X] [Module ℝ X]
    (p : X × X) (x : X) :
    merge X (p, x) =
      by classical exact if x = p.1 ∧ x = p.2 then (0 : EReal) else ⊤ := by
  classical
  by_cases h : x = p.1 ∧ x = p.2
  · have hmem : (p, x) ∈ Set.range (fun z : X ↦ ((z, z), z)) :=
      ⟨x, Prod.ext (Prod.ext h.1 h.2) rfl⟩
    rw [merge_def]; dsimp only
    rw [VariationalAnalysis.charIndicator_of_mem hmem]
    split_ifs; rfl
  · have hnot : (p, x) ∉ Set.range (fun z : X ↦ ((z, z), z)) := by
      rintro ⟨z, hz⟩
      obtain ⟨hz12, hz0⟩ := Prod.mk.inj hz
      obtain ⟨hz1, hz2⟩ := Prod.mk.inj hz12
      exact h ⟨hz0.symm.trans hz1, hz0.symm.trans hz2⟩
    rw [merge_def]; dsimp only
    rw [VariationalAnalysis.charIndicator_of_notMem hnot]
    split_ifs; rfl

/-- The symmetry swap convex bifunction `X × Y ⇸ Y × X` induced by coordinate transposition. -/
noncomputable def swap (X Y : Type*) [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] : ConvexBifunction (X × Y) (Y × X) :=
  ofLinear (LinearEquiv.prodComm ℝ X Y).toLinearMap

/-- Definitional unfolding of `ConvexBifunction.swap`. -/
theorem swap_def (X Y : Type*) [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y] :
    swap X Y = ofLinear (LinearEquiv.prodComm ℝ X Y).toLinearMap := (rfl)

/-- Pointwise evaluation of the swap convex bifunction. -/
@[grind =] theorem swap_apply {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] (p : X × Y) (q : Y × X) :
    swap X Y (p, q) =
      by classical exact if q.1 = p.2 ∧ q.2 = p.1 then (0 : EReal) else ⊤ := by
  classical
  rw [swap_def, ofLinear_apply]
  exact ite_zero_top_congr Prod.ext_iff

end Frobenius

section FrobeniusLaws

variable {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y]

/-- Swapping twice yields the identity bifunction. -/
@[simp] theorem swap_comp_swap :
    (swap Y X).comp (swap X Y) = ConvexBifunction.id (X × Y) := by
  rw [swap_def, swap_def, ofLinear_comp]
  refine (congrArg ofLinear ?_).trans ofLinear_id
  ext x <;> simp

/-- **Special Frobenius identity**: merging a duplicated wire yields the identity bifunction. -/
@[simp] theorem merge_comp_duplicate :
    (merge X).comp (duplicate X) = ConvexBifunction.id X := by
  classical
  ext ⟨x, x'⟩
  rw [comp_apply]
  simp_rw [duplicate_apply, merge_apply, upperAdd_ite_zero_top]
  rw [iInf_ite_zero_top_eq, id_apply]
  apply ite_zero_top_congr
  exact ⟨fun ⟨_, ⟨hx1, _⟩, ⟨hx'1, _⟩⟩ ↦ hx1.trans hx'1.symm,
    fun h ↦ ⟨(x, x), ⟨rfl, rfl⟩, ⟨h.symm, h.symm⟩⟩⟩

/-- Commutativity of duplication under swap. -/
@[simp] theorem swap_comp_duplicate :
    (swap X X).comp (duplicate X) = duplicate X := by
  classical
  ext ⟨x, ⟨x₁, x₂⟩⟩
  rw [swap_def, ofLinear_equiv_comp, congr_apply, LinearEquiv.refl_symm, LinearEquiv.refl_apply]
  have hsymm : (LinearEquiv.prodComm ℝ X X).symm (x₁, x₂) = (x₂, x₁) := rfl
  rw [hsymm, duplicate_apply, duplicate_apply]
  exact ite_zero_top_congr and_comm

/-- Commutativity of merge under swap. -/
@[simp] theorem merge_comp_swap :
    (merge X).comp (swap X X) = merge X := by
  classical
  ext ⟨⟨x₁, x₂⟩, x⟩
  rw [swap_def, comp_ofLinear_equiv, congr_apply, LinearEquiv.symm_symm, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply]
  have hfwd : LinearEquiv.prodComm ℝ X X (x₁, x₂) = (x₂, x₁) := rfl
  rw [hfwd, merge_apply, merge_apply]
  exact ite_zero_top_congr and_comm

private lemma prodSum_duplicate_comp_duplicate_apply (x y₁ y₂ y₃ : X) :
    (((duplicate X).prodSum (ConvexBifunction.id X)).comp (duplicate X)) (x, ((y₁, y₂), y₃)) =
      by classical exact if x = y₁ ∧ x = y₂ ∧ x = y₃ then (0 : EReal) else ⊤ := by
  classical
  rw [comp_apply]
  simp_rw [prodSum_apply, duplicate_apply, id_apply, upperAdd_ite_zero_top]
  rw [iInf_ite_zero_top_eq]
  apply ite_zero_top_congr
  exact ⟨fun ⟨p, ⟨h1, h2⟩, ⟨⟨hy1, hy2⟩, hy3⟩⟩ ↦ ⟨h1.trans hy1, h1.trans hy2, h2.trans hy3⟩,
    fun ⟨hy1, hy2, hy3⟩ ↦ ⟨(x, x), ⟨rfl, rfl⟩, ⟨⟨hy1, hy2⟩, hy3⟩⟩⟩

private lemma id_prodSum_duplicate_comp_duplicate_apply (x y₁ y₂ y₃ : X) :
    (((ConvexBifunction.id X).prodSum (duplicate X)).comp (duplicate X)) (x, (y₁, (y₂, y₃))) =
      by classical exact if x = y₁ ∧ x = y₂ ∧ x = y₃ then (0 : EReal) else ⊤ := by
  classical
  rw [comp_apply]
  simp_rw [prodSum_apply, id_apply, duplicate_apply, upperAdd_ite_zero_top]
  rw [iInf_ite_zero_top_eq]
  apply ite_zero_top_congr
  exact ⟨fun ⟨p, ⟨h1, h2⟩, ⟨hy1, hy2, hy3⟩⟩ ↦ ⟨h1.trans hy1, h2.trans hy2, h2.trans hy3⟩,
    fun ⟨hy1, hy2, hy3⟩ ↦ ⟨(x, x), ⟨rfl, rfl⟩, ⟨hy1, hy2, hy3⟩⟩⟩

/-- Coassociativity of `ConvexBifunction.duplicate` up to canonical product reassociation. -/
theorem duplicate_coassoc :
    (ofLinear (LinearEquiv.prodAssoc ℝ X X X).toLinearMap).comp
        (((duplicate X).prodSum (ConvexBifunction.id X)).comp (duplicate X)) =
      ((ConvexBifunction.id X).prodSum (duplicate X)).comp (duplicate X) := by
  ext ⟨x, ⟨y₁, ⟨y₂, y₃⟩⟩⟩
  rw [ofLinear_equiv_comp, congr_apply, LinearEquiv.refl_symm, LinearEquiv.refl_apply]
  change (((duplicate X).prodSum (ConvexBifunction.id X)).comp (duplicate X))
      (x, ((y₁, y₂), y₃)) =
    (((ConvexBifunction.id X).prodSum (duplicate X)).comp (duplicate X)) (x, (y₁, (y₂, y₃)))
  rw [prodSum_duplicate_comp_duplicate_apply, id_prodSum_duplicate_comp_duplicate_apply]

private lemma merge_comp_merge_prodSum_id_apply (x₁ x₂ x₃ y : X) :
    ((merge X).comp ((merge X).prodSum (ConvexBifunction.id X))) (((x₁, x₂), x₃), y) =
      by classical exact if y = x₁ ∧ y = x₂ ∧ y = x₃ then (0 : EReal) else ⊤ := by
  classical
  rw [comp_apply]
  simp_rw [prodSum_apply, merge_apply, id_apply, upperAdd_ite_zero_top]
  rw [iInf_ite_zero_top_eq]
  apply ite_zero_top_congr
  exact ⟨fun ⟨p, ⟨⟨hx1, hx2⟩, hx3⟩, ⟨hy1, hy2⟩⟩ ↦
      ⟨hy1.trans hx1, hy1.trans hx2, hy2.trans hx3.symm⟩,
    fun ⟨hx1, hx2, hx3⟩ ↦ ⟨(y, y), ⟨⟨hx1, hx2⟩, hx3.symm⟩, ⟨rfl, rfl⟩⟩⟩

private lemma merge_comp_id_prodSum_merge_apply (x₁ x₂ x₃ y : X) :
    ((merge X).comp ((ConvexBifunction.id X).prodSum (merge X))) ((x₁, (x₂, x₃)), y) =
      by classical exact if y = x₁ ∧ y = x₂ ∧ y = x₃ then (0 : EReal) else ⊤ := by
  classical
  rw [comp_apply]
  simp_rw [prodSum_apply, merge_apply, id_apply, upperAdd_ite_zero_top]
  rw [iInf_ite_zero_top_eq]
  apply ite_zero_top_congr
  exact ⟨fun ⟨p, ⟨hx1, hx2, hx3⟩, ⟨hy1, hy2⟩⟩ ↦ ⟨hy1.trans hx1.symm, hy2.trans hx2, hy2.trans hx3⟩,
    fun ⟨hx1, hx2, hx3⟩ ↦ ⟨(y, y), ⟨hx1.symm, hx2, hx3⟩, ⟨rfl, rfl⟩⟩⟩

/-- Associativity of `ConvexBifunction.merge` up to canonical product reassociation. -/
theorem merge_assoc :
    (merge X).comp ((merge X).prodSum (ConvexBifunction.id X)) =
      ((merge X).comp ((ConvexBifunction.id X).prodSum (merge X))).comp
        (ofLinear (LinearEquiv.prodAssoc ℝ X X X).toLinearMap) := by
  ext ⟨⟨⟨x₁, x₂⟩, x₃⟩, y⟩
  rw [comp_ofLinear_equiv, congr_apply, LinearEquiv.symm_symm, LinearEquiv.refl_symm,
    LinearEquiv.refl_apply]
  change ((merge X).comp ((merge X).prodSum (ConvexBifunction.id X))) (((x₁, x₂), x₃), y) =
    ((merge X).comp ((ConvexBifunction.id X).prodSum (merge X))) ((x₁, (x₂, x₃)), y)
  rw [merge_comp_merge_prodSum_id_apply, merge_comp_id_prodSum_merge_apply]

private lemma duplicate_comp_merge_apply (a b c d : X) :
    ((duplicate X).comp (merge X)) ((a, b), (c, d)) =
      by classical exact if (a = b ∧ a = c) ∧ a = d then (0 : EReal) else ⊤ := by
  classical
  rw [comp_apply]
  simp_rw [merge_apply, duplicate_apply, upperAdd_ite_zero_top]
  rw [iInf_ite_zero_top_eq]
  apply ite_zero_top_congr
  exact ⟨fun ⟨x, ⟨ha, hb⟩, ⟨hc, hd⟩⟩ ↦ ⟨⟨ha.symm.trans hb, ha.symm.trans hc⟩, ha.symm.trans hd⟩,
    fun ⟨⟨hab, hac⟩, had⟩ ↦ ⟨a, ⟨rfl, hab⟩, ⟨hac, had⟩⟩⟩

/-- **Left Frobenius law** relating `duplicate` and `merge`. -/
theorem frobenius_left :
    ((ConvexBifunction.id X).prodSum (merge X)).comp
        ((ofLinear (LinearEquiv.prodAssoc ℝ X X X).toLinearMap).comp
          ((duplicate X).prodSum (ConvexBifunction.id X))) =
      (duplicate X).comp (merge X) := by
  classical
  ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rw [comp_apply, ofLinear_equiv_comp]
  have hsymm : ∀ p : X × (X × X),
      (((duplicate X).prodSum (ConvexBifunction.id X)).congr
        (LinearEquiv.refl ℝ (X × X)) (LinearEquiv.prodAssoc ℝ X X X)) ((a, b), p) =
      EReal.upperAdd (duplicate X (a, (p.1, p.2.1))) (ConvexBifunction.id X (b, p.2.2)) :=
    fun _ ↦ rfl
  simp_rw [hsymm, prodSum_apply, duplicate_apply, id_apply, merge_apply, upperAdd_ite_zero_top]
  rw [iInf_ite_zero_top_eq, duplicate_comp_merge_apply]
  apply ite_zero_top_congr
  exact ⟨fun ⟨p, ⟨⟨h1, h2⟩, hb⟩, ⟨hc, ⟨hd1, hd2⟩⟩⟩ ↦
      ⟨⟨(hb.trans (hd2.symm.trans (hd1.trans h2.symm))).symm, h1.trans hc⟩, h2.trans hd1.symm⟩,
    fun ⟨⟨hab, hac⟩, had⟩ ↦ ⟨(a, (a, a)), ⟨⟨rfl, rfl⟩, hab.symm⟩, ⟨hac, ⟨had.symm, had.symm⟩⟩⟩⟩

/-- **Right Frobenius law** relating `duplicate` and `merge`. -/
theorem frobenius_right :
    ((merge X).prodSum (ConvexBifunction.id X)).comp
        ((ofLinear (LinearEquiv.prodAssoc ℝ X X X).symm.toLinearMap).comp
          ((ConvexBifunction.id X).prodSum (duplicate X))) =
      (duplicate X).comp (merge X) := by
  classical
  ext ⟨⟨a, b⟩, ⟨c, d⟩⟩
  rw [comp_apply, ofLinear_equiv_comp]
  have hfwd : ∀ p : (X × X) × X,
      (((ConvexBifunction.id X).prodSum (duplicate X)).congr
        (LinearEquiv.refl ℝ (X × X)) (LinearEquiv.prodAssoc ℝ X X X).symm) ((a, b), p) =
      EReal.upperAdd (ConvexBifunction.id X (a, p.1.1)) (duplicate X (b, (p.1.2, p.2))) :=
    fun _ ↦ rfl
  simp_rw [hfwd, prodSum_apply, id_apply, duplicate_apply, merge_apply, upperAdd_ite_zero_top]
  rw [iInf_ite_zero_top_eq, duplicate_comp_merge_apply]
  apply ite_zero_top_congr
  exact ⟨fun ⟨p, ⟨ha, ⟨hb1, hb2⟩⟩, ⟨⟨hc1, hc2⟩, hd⟩⟩ ↦
      ⟨⟨ha.trans (hc1.symm.trans (hc2.trans hb1.symm)), ha.trans hc1.symm⟩,
        ha.trans (hc1.symm.trans (hc2.trans (hb1.symm.trans (hb2.trans hd))))⟩,
    fun ⟨⟨hab, hac⟩, had⟩ ↦
      ⟨((a, a), a), ⟨rfl, ⟨hab.symm, hab.symm⟩⟩, ⟨⟨hac.symm, hac.symm⟩, had⟩⟩⟩

end FrobeniusLaws

end ConvexBifunction

end PaperLib.Optimization
