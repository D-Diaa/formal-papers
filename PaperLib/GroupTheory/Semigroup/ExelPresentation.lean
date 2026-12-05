module

public import PaperLib.GroupTheory.GroupAction.PartialAction
public import PaperLib.GroupTheory.Semigroup.InversePremorphism
public import PaperLib.GroupTheory.Semigroup.InverseQuotient
public import Mathlib.Algebra.Free

/-!
# Universal Presentation, Normal Form, and Partial-Action Correspondence for Exel's Monoid

Universal generator-and-relations presentation, idempotent normal-form theory, and Exel
partial-action correspondence (Exel 1998, Section 2 & Theorem 4.2) directly on top of
`InverseSemigroup.ExelMonoid G`, `(InverseSemigroup.PartialPerm X)ᵐᵒᵖ`, and `PartialMulAction G X`:

1. **Defining relations, idempotents $\gamma_g$, and normal form**: `[g] := ExelMonoid.of g`
   satisfies `(S1)` $[g^{-1}][g][h] = [g^{-1}][gh]$, `(S2)` $[g][h][h^{-1}] = [gh][h^{-1}]$, and
   `(S3)` $[g][1] = [g]$ (with $[1][g] = [g]$). With `gamma g = of g * of g⁻¹`, `gammaProd S`, and
   `listGammaProd l`, every element of `ExelMonoid G` has a unique reduced normal form
   `gammaProd S * of g` (`1 ∉ S`, `g ∉ S`), with exact involution and idempotent-matching criteria.
2. **Exel maps, universal property, and abstract presentation**: Every `IsExelMap f` into a
   semigroup `S` automatically satisfies `f 1 * f g = f g` and `IsSemigroupInverse (f g) (f g⁻¹)`
   (`f g⁻¹ = star (f g)` in any inverse semigroup), lifting uniquely to `lift f hf` (and
   `liftMonoidHom` when `f 1 = 1`). The quotient `ExelPresentation G := (exelCon G).Quotient` of
   `FreeSemigroup G` by `(S1)–(S3)` is canonically isomorphic to `ExelMonoid G`.
3. **Partial-action correspondence & witnesses**: Unital Exel maps `G → (PartialPerm X)ᵐᵒᵖ` match
   `IsExelPremorphism`, yielding `partialMulActionEquivMonoidHom : PartialMulAction G X ≃
   (ExelMonoid G →* (PartialPerm X)ᵐᵒᵖ)`. Non-unitality is strictly weaker (`constBotMulHom`), and
   concrete `[Nontrivial]` witnesses are given on `Multiplicative ℤ` and `Multiplicative (ZMod 2)`.

## Main declarations

- `ExelMonoid.of_inv_mul_of_mul_of`, `ExelMonoid.of_mul_of_mul_of_inv`,
  `ExelMonoid.of_mul_of_one`, `ExelMonoid.of_one_mul_of`, `ExelMonoid.gamma`,
  `ExelMonoid.gammaProd`, `ExelMonoid.listGammaProd`, `ExelMonoid.listGammaProd_eq_gammaProd`.
- `ExelMonoid.eq_gammaProd_mul_of`, `ExelMonoid.gammaProd_mul_of_eq_iff`,
  `ExelMonoid.gammaProd_mul_of_eq_iff_sdiff`, `ExelMonoid.existsUnique_normalForm`,
  `ExelMonoid.existsUnique_normalForm_idempotent`, `ExelMonoid.star_gammaProd_mul_of`,
  `ExelMonoid.mul_star_self_eq`, `ExelMonoid.star_mul_self_eq`, `ExelMonoid.mul_star_self_eq_iff`,
  `ExelMonoid.star_mul_self_eq_iff`, `ExelMonoid.mul_star_self_eq_star_mul_self_iff`,
  `ExelMonoid.star_mul_self_eq_mul_star_self_iff`,
  `ExelMonoid.mul_star_self_eq_star_mul_self_normalForm_iff`,
  `ExelMonoid.star_mul_self_eq_mul_star_self_normalForm_iff`.
- `ExelMonoid.IsExelMap`, `ExelMonoid.IsUnitalExelMap`, `ExelMonoid.lift`, `ExelMonoid.hom_ext`,
  `ExelMonoid.liftEquiv`, `ExelMonoid.liftMonoidHom`, `ExelMonoid.liftMonoidHomEquiv`,
  `ExelMonoid.map_star`, `ExelRel`, `exelCon`, `ExelPresentation`, `ExelPresentation.of`,
  `ExelPresentation.lift`, `exelPresentationMulEquiv`.
- `ExelMonoid.isExelMap_op_and_one_iff_isExelPremorphism`,
  `ExelMonoid.isExelMap_op_iff_isExelPremorphism`, `ExelMonoid.partialMulActionEquivMonoidHom`,
  `ExelMonoid.constBotMulHom`, `ExelMonoid.not_mem_range_toMulHom_constBotMulHom`.
- `ExelMonoid.isExelMap_of_multiplicative_int`, `ExelMonoid.not_isExelMap_step_multiplicative_int`,
  `ExelMonoid.zmodTwoFinThreeExelHom`, `ExelMonoid.zmodTwoFinThreeExelHom_ne_one`,
  `ExelMonoid.constBotMulHom_multiplicative_int_nat_ne_one`.
-/

@[expose] public section

namespace InverseSemigroup

/-! ### 1. Defining Relations, Idempotents `gamma` & `gammaProd`, and Normal Form -/

namespace ExelMonoid

private lemma exists_list_subset {α : Type*} (A : Finset α) :
    ∃ l : List α, ∀ a : α, a ∈ l ↔ a ∈ A := by
  obtain ⟨k, hk⟩ := Quot.exists_rep A.val
  exact ⟨k, fun _ ↦ by rw [Finset.mem_def, ← hk]; exact Iff.rfl⟩

section GeneratorsAndGamma

variable {G : Type*} [Group G]

private lemma mul_eq_one_iff {g a : G} : g * a = 1 ↔ a = g⁻¹ := by
  rw [← eq_inv_mul_iff_mul_eq, mul_one]

private lemma mem_image_mul_iff [DecidableEq G] {S : Finset G} {g a : G} :
    a ∈ S.image (g * ·) ↔ g⁻¹ * a ∈ S := by
  rw [Finset.mem_image]
  exact ⟨fun ⟨b, hb, hba⟩ ↦ by simpa only [← hba, inv_mul_cancel_left] using hb,
    fun h ↦ ⟨g⁻¹ * a, h, mul_inv_cancel_left g a⟩⟩

/-- Relation `(S1)` in `ExelMonoid G`: $[g^{-1}][g][h] = [g^{-1}][gh]$. -/
theorem of_inv_mul_of_mul_of (g h : G) : of g⁻¹ * of g * of h = of g⁻¹ * of (g * h) := by
  refine ExelMonoid.ext (Finset.ext fun a ↦ ?_) (by simp only [mul_val, val_of, mul_assoc])
  have h2 : g * a = g * h ↔ a = h := mul_right_inj g
  simp only [mem_mul_subset_iff, mul_val, val_of, mem_subset_of_iff, inv_mul_cancel, inv_one,
    one_mul, inv_inv, mul_eq_one_iff, h2, mul_eq_left]; tauto

/-- Relation `(S2)` in `ExelMonoid G`: $[g][h][h^{-1}] = [gh][h^{-1}]$. -/
theorem of_mul_of_mul_of_inv (g h : G) : of g * of h * of h⁻¹ = of (g * h) * of h⁻¹ := by
  simpa only [star_mul, star_of, inv_inv, mul_inv_rev, mul_assoc] using
    congrArg star (of_inv_mul_of_mul_of h⁻¹ g⁻¹)

/-- Relation `(S3)` in `ExelMonoid G`: $[g][1] = [g]$. -/
@[grind =] theorem of_mul_of_one (g : G) : of g * of 1 = of g := by rw [of_one, mul_one]

/-- Left identity law in `ExelMonoid G`: $[1][g] = [g]$. -/
@[grind =] theorem of_one_mul_of (g : G) : of 1 * of g = of g := by rw [of_one, one_mul]

/-- The canonical generating idempotent $\gamma_g = [g][g^{-1}] \in \mathcal{S}(G)$. -/
noncomputable def gamma (g : G) : ExelMonoid G := of g * of g⁻¹

/-- Definitional unfolding of `ExelMonoid.gamma`. -/
lemma gamma_def (g : G) : gamma g = of g * of g⁻¹ := rfl

/-- The group component of `gamma g` is `1`. -/
@[simp, grind =] lemma gamma_val (g : G) : (gamma g).val = 1 := by
  rw [gamma_def, mul_val, val_of, val_of, mul_inv_cancel]

/-- Membership criterion for `(gamma g).subset`. -/
@[simp, grind =] theorem mem_gamma_subset_iff {g a : G} :
    a ∈ (gamma g).subset ↔ a = 1 ∨ a = g := by
  rw [gamma_def, mem_mul_subset_iff, val_of, mem_subset_of_iff, mem_subset_of_iff,
    mul_eq_one_iff, inv_inv, mul_eq_left]; tauto

/-- Explicit formula for `(gamma g).subset` when `[DecidableEq G]` is available. -/
@[simp] theorem gamma_subset [DecidableEq G] (g : G) : (gamma g).subset = {1, g} :=
  Finset.ext fun _ ↦ by rw [mem_gamma_subset_iff, Finset.mem_insert, Finset.mem_singleton]

/-- The generating idempotent at `1` equals `1`. -/
@[simp, grind =] theorem gamma_one : gamma (1 : G) = 1 := by
  rw [gamma_def, inv_one, of_one, mul_one]

/-- Every `gamma g` is an idempotent of `ExelMonoid G`. -/
theorem gamma_mem_idempotents (g : G) : gamma g ∈ idempotents (ExelMonoid G) :=
  mem_idempotents_iff.mpr (gamma_val g)

/-- Idempotence of `gamma g`: $\gamma_g \gamma_g = \gamma_g$. -/
@[simp, grind =] theorem gamma_mul_gamma_self (g : G) : gamma g * gamma g = gamma g :=
  gamma_mem_idempotents g

/-- Commutativity of generating idempotents: $\gamma_g \gamma_h = \gamma_h \gamma_g$. -/
theorem gamma_comm (g h : G) : gamma g * gamma h = gamma h * gamma g :=
  InverseSemigroup.comm_of_idempotent (gamma_mem_idempotents g) (gamma_mem_idempotents h)

/-- Every generating idempotent `gamma g` is self-adjoint under `star`. -/
@[simp, grind =] theorem star_gamma (g : G) : star (gamma g) = gamma g :=
  star_eq_self_of_mem_idempotents (gamma_mem_idempotents g)

/-- Commutation law moving a generator past an idempotent: $[g] \gamma_h = \gamma_{gh} [g]$. -/
theorem of_mul_gamma (g h : G) : of g * gamma h = gamma (g * h) * of g := by
  refine ExelMonoid.ext (Finset.ext fun a ↦ ?_)
    (by simp only [mul_val, val_of, gamma_val, mul_one, one_mul])
  have h2 : g⁻¹ * a = h ↔ a = g * h := inv_mul_eq_iff_eq_mul
  simp only [mem_mul_subset_iff, val_of, gamma_val, inv_one, one_mul, mem_subset_of_iff,
    mem_gamma_subset_iff, mul_eq_one_iff, inv_inv, h2]; tauto

/-- Reverse commutation law: $\gamma_h [g] = [g] \gamma_{g^{-1} h}$. -/
theorem gamma_mul_of (g h : G) : gamma h * of g = of g * gamma (g⁻¹ * h) := by
  simpa only [mul_inv_cancel_left] using (of_mul_gamma g (g⁻¹ * h)).symm

/-- Left absorption: $\gamma_g [g] = [g]$. -/
@[simp, grind =] theorem gamma_self_mul_of (g : G) : gamma g * of g = of g := by
  rw [gamma_def, ← star_of, InverseSemigroup.mul_star_mul_self]

/-- Right absorption: $[g] \gamma_{g^{-1}} = [g]$. -/
@[simp, grind =] theorem of_mul_gamma_inv (g : G) : of g * gamma g⁻¹ = of g := by
  rw [of_mul_gamma, mul_inv_cancel, gamma_one, one_mul]

/-- Finite idempotent product $\prod_{s \in S} \gamma_s = (S \cup \{1\}, 1)$ in `ExelMonoid G`. -/
noncomputable def gammaProd (S : Finset G) : ExelMonoid G :=
  let _ := Classical.decEq G
  { subset := insert 1 S, val := 1,
    one_mem := Finset.mem_insert_self 1 S, val_mem := Finset.mem_insert_self 1 S }

/-- The group component of `gammaProd S` is `1`. -/
@[simp, grind =] lemma gammaProd_val (S : Finset G) : (gammaProd S).val = 1 := rfl

/-- Membership criterion for `(gammaProd S).subset`. -/
@[simp, grind =] theorem mem_gammaProd_subset_iff {S : Finset G} {a : G} :
    a ∈ (gammaProd S).subset ↔ a = 1 ∨ a ∈ S := by
  classical
  exact Finset.mem_insert

/-- Explicit formula for `(gammaProd S).subset` when `[DecidableEq G]` is available. -/
@[simp] theorem gammaProd_subset [DecidableEq G] (S : Finset G) :
    (gammaProd S).subset = insert 1 S :=
  Finset.ext fun _ ↦ by rw [mem_gammaProd_subset_iff, Finset.mem_insert]

/-- The empty idempotent product is `1`. -/
@[simp, grind =] theorem gammaProd_empty : gammaProd (∅ : Finset G) = 1 :=
  ExelMonoid.ext (Finset.ext fun _ ↦ by
    simp only [mem_gammaProd_subset_iff, Finset.notMem_empty, or_false, one_subset,
      Finset.mem_singleton]) rfl

/-- The singleton idempotent product `gammaProd {g}` equals `gamma g`. -/
@[simp, grind =] theorem gammaProd_singleton (g : G) : gammaProd ({g} : Finset G) = gamma g :=
  ExelMonoid.ext (Finset.ext fun _ ↦ by
    simp only [mem_gammaProd_subset_iff, Finset.mem_singleton, mem_gamma_subset_iff])
    (gamma_val g).symm

/-- Every `gammaProd S` is an idempotent of `ExelMonoid G`. -/
theorem gammaProd_mem_idempotents (S : Finset G) : gammaProd S ∈ idempotents (ExelMonoid G) :=
  mem_idempotents_iff.mpr rfl

/-- Every `gammaProd S` is self-adjoint under `star`. -/
@[simp, grind =] theorem star_gammaProd (S : Finset G) : star (gammaProd S) = gammaProd S :=
  star_eq_self_of_mem_idempotents (gammaProd_mem_idempotents S)

/-- Multiplication of `gammaProd` elements corresponds to union of finite sets. -/
@[simp] theorem gammaProd_mul_gammaProd [DecidableEq G] (S T : Finset G) :
    gammaProd S * gammaProd T = gammaProd (S ∪ T) := by
  refine ExelMonoid.ext (Finset.ext fun _ ↦ ?_) (mul_one (1 : G))
  simp only [mem_mul_subset_iff, gammaProd_val, inv_one, one_mul, mem_gammaProd_subset_iff,
    Finset.mem_union]; tauto

/-- Union formula for `gammaProd`: `gammaProd (S ∪ T) = gammaProd S * gammaProd T`. -/
theorem gammaProd_union [DecidableEq G] (S T : Finset G) :
    gammaProd (S ∪ T) = gammaProd S * gammaProd T := (gammaProd_mul_gammaProd S T).symm

/-- Insertion formula for `gammaProd`: `gammaProd (insert g S) = gamma g * gammaProd S`. -/
theorem gammaProd_insert [DecidableEq G] (g : G) (S : Finset G) :
    gammaProd (insert g S) = gamma g * gammaProd S := by
  rw [← Finset.singleton_union, gammaProd_union, gammaProd_singleton]

/-- Commutativity of `gammaProd` elements. -/
theorem gammaProd_comm (S T : Finset G) : gammaProd S * gammaProd T = gammaProd T * gammaProd S :=
  InverseSemigroup.comm_of_idempotent (gammaProd_mem_idempotents S) (gammaProd_mem_idempotents T)

/-- Idempotence of `gammaProd S`. -/
@[simp, grind =] theorem gammaProd_mul_self (S : Finset G) :
    gammaProd S * gammaProd S = gammaProd S := gammaProd_mem_idempotents S

/-- Equality criterion for `gammaProd S = gammaProd T` without requiring `[DecidableEq G]`. -/
theorem gammaProd_eq_iff {S T : Finset G} :
    gammaProd S = gammaProd T ↔ ∀ a : G, (a = 1 ∨ a ∈ S) ↔ (a = 1 ∨ a ∈ T) :=
  ⟨fun h a ↦ by
      simpa only [mem_gammaProd_subset_iff] using
        eq_iff_iff.mp (congrArg (fun x : ExelMonoid G ↦ a ∈ x.subset) h),
    fun h ↦ ExelMonoid.ext (Finset.ext fun a ↦ by
      simpa only [mem_gammaProd_subset_iff] using h a) rfl⟩

/-- Commutation of a generator `[g]` past a finite idempotent product `gammaProd S`. -/
theorem of_mul_gammaProd [DecidableEq G] (g : G) (S : Finset G) :
    of g * gammaProd S = gammaProd (S.image (g * ·)) * of g := by
  refine ExelMonoid.ext (Finset.ext fun _ ↦ ?_)
    (by simp only [mul_val, val_of, gammaProd_val, mul_one, one_mul])
  simp only [mem_mul_subset_iff, val_of, gammaProd_val, inv_one, one_mul, mem_subset_of_iff,
    mem_gammaProd_subset_iff, mul_eq_one_iff, inv_inv, mem_image_mul_iff]; tauto

/-- Ordered list product $\gamma_{s_1} \cdots \gamma_{s_n}$ in `ExelMonoid G`. -/
noncomputable def listGammaProd (l : List G) : ExelMonoid G := (l.map gamma).prod

/-- Definitional unfolding of `ExelMonoid.listGammaProd`. -/
lemma listGammaProd_def (l : List G) : listGammaProd l = (l.map gamma).prod := rfl

/-- The list idempotent product of `[]` is `1`. -/
@[simp, grind =] lemma listGammaProd_nil : listGammaProd ([] : List G) = 1 := rfl

/-- Step law for `listGammaProd`. -/
@[simp, grind =] lemma listGammaProd_cons (g : G) (l : List G) :
    listGammaProd (g :: l) = gamma g * listGammaProd l := rfl

/-- Append law for `listGammaProd`. -/
@[simp] theorem listGammaProd_append (l₁ l₂ : List G) :
    listGammaProd (l₁ ++ l₂) = listGammaProd l₁ * listGammaProd l₂ := by
  simp only [listGammaProd_def, List.map_append, List.prod_append]

/-- The group component of `listGammaProd l` is `1`. -/
@[simp, grind =] theorem val_listGammaProd (l : List G) : (listGammaProd l).val = 1 := by
  induction l with
  | nil => rfl
  | cons g t ih => rw [listGammaProd_cons, mul_val, gamma_val, ih, mul_one]

/-- Membership criterion for `(listGammaProd l).subset`. -/
@[simp, grind =] theorem mem_listGammaProd_subset_iff {l : List G} {a : G} :
    a ∈ (listGammaProd l).subset ↔ a = 1 ∨ a ∈ l := by
  induction l with
  | nil =>
    simp only [listGammaProd_nil, one_subset, Finset.mem_singleton, List.not_mem_nil, or_false]
  | cons g t ih =>
    simp only [listGammaProd_cons, mem_mul_subset_iff, gamma_val, inv_one, one_mul,
      mem_gamma_subset_iff, ih, List.mem_cons]; tauto

/-- Identification of the list product `listGammaProd l` with `gammaProd l.toFinset`. -/
theorem listGammaProd_eq_gammaProd [DecidableEq G] (l : List G) :
    listGammaProd l = gammaProd l.toFinset :=
  ExelMonoid.ext (Finset.ext fun _ ↦ by
    simp only [mem_listGammaProd_subset_iff, mem_gammaProd_subset_iff, List.mem_toFinset])
    (val_listGammaProd l)

end GeneratorsAndGamma

section NormalForm

variable {G : Type*} [Group G]

/-- The group component of `gammaProd S * of g` is `g`. -/
@[grind =] lemma val_gammaProd_mul_of (S : Finset G) (g : G) :
    (gammaProd S * of g).val = g := by rw [mul_val, gammaProd_val, val_of, one_mul]

/-- Membership criterion for `(gammaProd S * of g).subset` without `[DecidableEq G]`. -/
@[grind =] theorem mem_gammaProd_mul_of_subset_iff {S : Finset G} {g a : G} :
    a ∈ (gammaProd S * of g).subset ↔ a = 1 ∨ a = g ∨ a ∈ S := by
  simp only [mem_mul_subset_iff, gammaProd_val, inv_one, one_mul, mem_gammaProd_subset_iff,
    mem_subset_of_iff]; tauto

/-- Explicit formula for `(gammaProd S * of g).subset` when `[DecidableEq G]` is available. -/
theorem gammaProd_mul_of_subset [DecidableEq G] (S : Finset G) (g : G) :
    (gammaProd S * of g).subset = S ∪ {1, g} :=
  Finset.ext fun _ ↦ by
    simp only [mem_gammaProd_mul_of_subset_iff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]; tauto

/-- Every element `x : ExelMonoid G` factors as `gammaProd x.subset * of x.val`. -/
theorem eq_gammaProd_mul_of (x : ExelMonoid G) : x = gammaProd x.subset * of x.val :=
  ExelMonoid.ext (Finset.ext fun _ ↦ by
    rw [mem_gammaProd_mul_of_subset_iff]
    exact ⟨fun ha ↦ Or.inr (Or.inr ha), fun h ↦ by
      rcases h with rfl | rfl | ha; exacts [x.one_mem, x.val_mem, ha]⟩)
    (val_gammaProd_mul_of x.subset x.val).symm

/-- Equality criterion for normal-form products `gammaProd S * of g = gammaProd T * of l`. -/
theorem gammaProd_mul_of_eq_iff {S T : Finset G} {g l : G} :
    gammaProd S * of g = gammaProd T * of l ↔
      g = l ∧ ∀ a : G, (a = 1 ∨ a = g ∨ a ∈ S) ↔ (a = 1 ∨ a = l ∨ a ∈ T) :=
  ⟨fun h ↦ ⟨by simpa only [val_gammaProd_mul_of] using congrArg val h, fun a ↦ by
      simpa only [mem_gammaProd_mul_of_subset_iff] using
        eq_iff_iff.mp (congrArg (fun x : ExelMonoid G ↦ a ∈ x.subset) h)⟩,
    fun ⟨hgl, hsub⟩ ↦ by
      subst hgl; exact ExelMonoid.ext (Finset.ext fun a ↦ by
        simpa only [mem_gammaProd_mul_of_subset_iff] using hsub a) rfl⟩

/-- Reduced equality criterion for normal-form products using set differences `S \ {1, g}`. -/
theorem gammaProd_mul_of_eq_iff_sdiff [DecidableEq G] {S T : Finset G} {g l : G} :
    gammaProd S * of g = gammaProd T * of l ↔ g = l ∧ S \ {1, g} = T \ {1, l} := by
  rw [gammaProd_mul_of_eq_iff]
  refine and_congr_right fun hgl ↦ ?_
  subst hgl
  refine ⟨fun h ↦ Finset.ext fun a ↦ ?_, fun h a ↦ ?_⟩
  · simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    have ha := h a; tauto
  · have ha := Finset.ext_iff.mp h a
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    tauto

/-- Unique reduced normal form over finite subsets disjoint from `{1, x.val}`. -/
theorem existsUnique_normalForm (x : ExelMonoid G) :
    ∃! S : {S : Finset G // (1 : G) ∉ S ∧ x.val ∉ S}, x = gammaProd S.1 * of x.val := by
  classical
  let S₀ : {S : Finset G // (1 : G) ∉ S ∧ x.val ∉ S} := ⟨x.subset \ {1, x.val}, by simp, by simp⟩
  have hS₀ : x = gammaProd S₀.1 * of x.val := (eq_gammaProd_mul_of x).trans <|
    gammaProd_mul_of_eq_iff_sdiff.mpr ⟨rfl, (Finset.sdiff_idem x.subset {1, x.val}).symm⟩
  refine ⟨S₀, hS₀, fun T hT ↦ Subtype.ext ?_⟩
  have hsd := (gammaProd_mul_of_eq_iff_sdiff.mp (hT.symm.trans hS₀)).2
  have hT_eq : T.1 \ {1, x.val} = T.1 := Finset.ext fun _ ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or,
      and_iff_left_iff_imp]; exact fun hb ↦ ⟨fun h ↦ T.2.1 (h ▸ hb), fun h ↦ T.2.2 (h ▸ hb)⟩
  rwa [hT_eq, Finset.sdiff_idem] at hsd

/-- Unique reduced normal form for every idempotent `x ∈ idempotents (ExelMonoid G)`. -/
theorem existsUnique_normalForm_idempotent {x : ExelMonoid G}
    (hx : x ∈ idempotents (ExelMonoid G)) :
    ∃! S : {S : Finset G // (1 : G) ∉ S}, x = gammaProd S.1 := by
  have hval : x.val = 1 := mem_idempotents_iff.mp hx
  obtain ⟨S₀, hS₀, huniq⟩ := existsUnique_normalForm x
  refine ⟨⟨S₀.1, S₀.2.1⟩, by simpa only [hval, of_one, mul_one] using hS₀, fun T hT ↦ ?_⟩
  have hEq := huniq ⟨T.1, T.2, hval.symm ▸ T.2⟩ (by simpa only [hval, of_one, mul_one] using hT)
  exact Subtype.ext (show T.1 = S₀.1 from congrArg Subtype.val hEq)

/-- Exact involution formula on a normal-form product `gammaProd S * of g`. -/
theorem star_gammaProd_mul_of [DecidableEq G] (S : Finset G) (g : G) :
    star (gammaProd S * of g) = gammaProd (S.image (g⁻¹ * ·)) * of g⁻¹ := by
  refine ExelMonoid.ext (Finset.ext fun _ ↦ ?_) (by simp only [star_val, val_gammaProd_mul_of])
  simp only [mem_star_subset_iff, val_gammaProd_mul_of, mem_gammaProd_mul_of_subset_iff,
    mul_eq_one_iff, mul_eq_left, mem_image_mul_iff, inv_inv]; tauto

/-- Range idempotent formula: `x * star x = gammaProd x.subset`. -/
theorem mul_star_self_eq (x : ExelMonoid G) : x * star x = gammaProd x.subset := by
  refine ExelMonoid.ext (Finset.ext fun _ ↦ ?_)
    (by rw [mul_val, star_val, mul_inv_cancel, gammaProd_val])
  simp only [mem_mul_subset_iff, mem_star_subset_iff, mul_inv_cancel_left, or_self,
    mem_gammaProd_subset_iff]
  exact ⟨Or.inr, fun h ↦ h.elim (fun h1 ↦ h1 ▸ x.one_mem) id⟩

/-- Domain idempotent formula: `star x * x = gammaProd (star x).subset`. -/
theorem star_mul_self_eq (x : ExelMonoid G) : star x * x = gammaProd (star x).subset := by
  simpa only [star_star] using mul_star_self_eq (star x)

/-- Subset membership for `x * star x`. -/
@[grind =] theorem mem_mul_star_self_subset_iff {x : ExelMonoid G} {a : G} :
    a ∈ (x * star x).subset ↔ a ∈ x.subset := by
  rw [mul_star_self_eq, mem_gammaProd_subset_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ h1 ▸ x.one_mem) id, Or.inr⟩

/-- Subset membership for `star x * x`. -/
@[grind =] theorem mem_star_mul_self_subset_iff {x : ExelMonoid G} {a : G} :
    a ∈ (star x * x).subset ↔ x.val * a ∈ x.subset := by
  rw [star_mul_self_eq, mem_gammaProd_subset_iff, mem_star_subset_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ by simpa only [h1, mul_one] using x.val_mem) id, Or.inr⟩

/-- Exact criterion for `x * star x = y * star y`. -/
theorem mul_star_self_eq_iff {x y : ExelMonoid G} :
    x * star x = y * star y ↔ x.subset = y.subset :=
  ⟨fun h ↦ Finset.ext fun a ↦ by
      simpa only [mem_mul_star_self_subset_iff] using
        eq_iff_iff.mp (congrArg (fun z : ExelMonoid G ↦ a ∈ z.subset) h),
    fun h ↦ by rw [mul_star_self_eq, mul_star_self_eq, h]⟩

/-- Exact criterion for `star x * x = star y * y`. -/
theorem star_mul_self_eq_iff {x y : ExelMonoid G} :
    star x * x = star y * y ↔ ∀ a : G, x.val * a ∈ x.subset ↔ y.val * a ∈ y.subset :=
  ⟨fun h a ↦ by
      simpa only [mem_star_mul_self_subset_iff] using
        eq_iff_iff.mp (congrArg (fun z : ExelMonoid G ↦ a ∈ z.subset) h),
    fun h ↦ ExelMonoid.ext (Finset.ext fun a ↦ by
      simpa only [mem_star_mul_self_subset_iff] using h a)
      (by simp only [mul_val, star_val, inv_mul_cancel])⟩

/-- Exact criterion for `x * star x = star y * y`. -/
theorem mul_star_self_eq_star_mul_self_iff {x y : ExelMonoid G} :
    x * star x = star y * y ↔ ∀ a : G, a ∈ x.subset ↔ y.val * a ∈ y.subset :=
  ⟨fun h a ↦ by
      simpa only [mem_mul_star_self_subset_iff, mem_star_mul_self_subset_iff] using
        eq_iff_iff.mp (congrArg (fun z : ExelMonoid G ↦ a ∈ z.subset) h),
    fun h ↦ ExelMonoid.ext (Finset.ext fun a ↦ by
      simpa only [mem_mul_star_self_subset_iff, mem_star_mul_self_subset_iff] using h a)
      (by simp only [mul_val, star_val, mul_inv_cancel, inv_mul_cancel])⟩

/-- Exact criterion for `star x * x = y * star y` (restricted-product composability). -/
theorem star_mul_self_eq_mul_star_self_iff {x y : ExelMonoid G} :
    star x * x = y * star y ↔ ∀ a : G, x.val * a ∈ x.subset ↔ a ∈ y.subset := by
  rw [eq_comm, mul_star_self_eq_star_mul_self_iff]; exact forall_congr' fun _ ↦ iff_comm

/-- Exact normal-form criterion for `(gammaProd S * of g) * star (gammaProd S * of g) =
star (gammaProd T * of l) * (gammaProd T * of l)` with left translation by `l⁻¹`. -/
theorem mul_star_self_eq_star_mul_self_normalForm_iff [DecidableEq G] (S T : Finset G) (g l : G) :
    (gammaProd S * of g) * star (gammaProd S * of g) =
        star (gammaProd T * of l) * (gammaProd T * of l) ↔
      ({1, g} : Finset G) ∪ S = ({1, l⁻¹} : Finset G) ∪ T.image (l⁻¹ * ·) := by
  rw [mul_star_self_eq_star_mul_self_iff, Finset.ext_iff]
  refine forall_congr' fun a ↦ ?_
  have hL : a ∈ (gammaProd S * of g).subset ↔ a ∈ ({1, g} : Finset G) ∪ S := by
    simp only [mem_gammaProd_mul_of_subset_iff, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]; tauto
  have hR : (gammaProd T * of l).val * a ∈ (gammaProd T * of l).subset ↔
      a ∈ ({1, l⁻¹} : Finset G) ∪ T.image (l⁻¹ * ·) := by
    simp only [val_gammaProd_mul_of, mem_gammaProd_mul_of_subset_iff, mul_eq_one_iff, mul_eq_left,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_image_mul_iff, inv_inv]; tauto
  rw [hL, hR]

/-- Exact normal-form criterion for restricted-product composability of `(gammaProd S * of g,
gammaProd T * of l)` with left translation by `g⁻¹`. -/
theorem star_mul_self_eq_mul_star_self_normalForm_iff [DecidableEq G] (S T : Finset G) (g l : G) :
    star (gammaProd S * of g) * (gammaProd S * of g) =
        (gammaProd T * of l) * star (gammaProd T * of l) ↔
      ({1, g⁻¹} : Finset G) ∪ S.image (g⁻¹ * ·) = ({1, l} : Finset G) ∪ T := by
  rw [eq_comm, mul_star_self_eq_star_mul_self_normalForm_iff, eq_comm]

end NormalForm

/-! ### 2. Exel Maps (`IsExelMap`) and Universal Property of `ExelMonoid G` -/

section ExelMaps

variable {G : Type*} [Group G]

/-- A map $f : G \to S$ into a semigroup $S$ is an *Exel map* if it satisfies `(S1)`
$f(g^{-1}) f(g) f(h) = f(g^{-1}) f(gh)$, `(S2)` $f(g) f(h) f(h^{-1}) = f(gh) f(h^{-1})$, and
`(S3)` $f(g) f(1) = f(g)$. -/
def IsExelMap {S : Type*} [Semigroup S] (f : G → S) : Prop :=
  (∀ g h : G, f g⁻¹ * f g * f h = f g⁻¹ * f (g * h)) ∧
    (∀ g h : G, f g * f h * f h⁻¹ = f (g * h) * f h⁻¹) ∧ (∀ g : G, f g * f 1 = f g)

/-- Definitional unfolding of `ExelMonoid.IsExelMap`. -/
lemma isExelMap_def {S : Type*} [Semigroup S] (f : G → S) :
    IsExelMap f = ((∀ g h : G, f g⁻¹ * f g * f h = f g⁻¹ * f (g * h)) ∧
      (∀ g h : G, f g * f h * f h⁻¹ = f (g * h) * f h⁻¹) ∧ (∀ g : G, f g * f 1 = f g)) := rfl

/-- Characterization of `ExelMonoid.IsExelMap`. -/
@[simp, grind =] theorem isExelMap_iff {S : Type*} [Semigroup S] {f : G → S} :
    IsExelMap f ↔ (∀ g h : G, f g⁻¹ * f g * f h = f g⁻¹ * f (g * h)) ∧
      (∀ g h : G, f g * f h * f h⁻¹ = f (g * h) * f h⁻¹) ∧ (∀ g : G, f g * f 1 = f g) := Iff.rfl

/-- The canonical generator map `ExelMonoid.of : G → ExelMonoid G` is an Exel map. -/
theorem isExelMap_of : IsExelMap (of (G := G)) :=
  ⟨of_inv_mul_of_mul_of, of_mul_of_mul_of_inv, of_mul_of_one⟩

namespace IsExelMap

variable {S : Type*} [Semigroup S] {f : G → S}

/-- Relation `(S1)` for an Exel map `f`. -/
lemma rel_left (hf : IsExelMap f) (g h : G) : f g⁻¹ * f g * f h = f g⁻¹ * f (g * h) := hf.1 g h

/-- Relation `(S2)` for an Exel map `f`. -/
lemma rel_right (hf : IsExelMap f) (g h : G) : f g * f h * f h⁻¹ = f (g * h) * f h⁻¹ := hf.2.1 g h

/-- Relation `(S3)` for an Exel map `f`. -/
lemma mul_one_right (hf : IsExelMap f) (g : G) : f g * f 1 = f g := hf.2.2 g

/-- Regularity law for an Exel map `f`: $f(g) f(g^{-1}) f(g) = f(g)$. -/
theorem mul_inv_mul_self (hf : IsExelMap f) (g : G) : f g * f g⁻¹ * f g = f g := by
  simpa only [inv_inv, inv_mul_cancel, hf.mul_one_right g] using hf.rel_left g⁻¹ g

/-- The left identity law $f(1) f(g) = f(g)$ follows automatically from `(S1)–(S3)`. -/
theorem one_mul_left (hf : IsExelMap f) (g : G) : f 1 * f g = f g := by
  calc f 1 * f g = f (g * g⁻¹) * f (g⁻¹)⁻¹ := by rw [mul_inv_cancel, inv_inv]
    _ = f g * f g⁻¹ * f (g⁻¹)⁻¹ := (hf.rel_right g g⁻¹).symm
    _ = f g * f g⁻¹ * f g := by rw [inv_inv]
    _ = f g := hf.mul_inv_mul_self g

/-- In any semigroup, `f g` and `f g⁻¹` are mutually semigroup-inverse. -/
theorem isSemigroupInverse (hf : IsExelMap f) (g : G) : IsSemigroupInverse (f g) (f g⁻¹) :=
  ⟨hf.mul_inv_mul_self g, by simpa only [inv_inv] using hf.mul_inv_mul_self g⁻¹⟩

/-- In an inverse semigroup `T`, an Exel map automatically satisfies $f(g^{-1}) = f(g)^*$. -/
theorem map_inv_eq_star {T : Type*} [InverseSemigroup T] {φ : G → T} (hφ : IsExelMap φ)
    (g : G) : φ g⁻¹ = star (φ g) :=
  (isSemigroupInverse_iff_eq_star (φ g) (φ g⁻¹)).mp (hφ.isSemigroupInverse g)

/-- Composing `ExelMonoid.of` with any semigroup homomorphism yields an Exel map. -/
theorem of_mulHom (φ : ExelMonoid G →ₙ* S) : IsExelMap (φ ∘ of) :=
  ⟨fun g h ↦ by simp only [Function.comp_apply, ← map_mul, of_inv_mul_of_mul_of],
    fun g h ↦ by simp only [Function.comp_apply, ← map_mul, of_mul_of_mul_of_inv],
    fun g ↦ by simp only [Function.comp_apply, ← map_mul, of_mul_of_one]⟩

private lemma map_mul_eps (hf : IsExelMap f) (g h : G) :
    f g * (f h * f h⁻¹) = (f (g * h) * f (g * h)⁻¹) * f g := by
  calc f g * (f h * f h⁻¹) = f g * f h * f h⁻¹ := (mul_assoc _ _ _).symm
    _ = f (g * h) * f h⁻¹ := hf.rel_right g h
    _ = (f (g * h) * f (g * h)⁻¹ * f (g * h)) * f h⁻¹ := by rw [hf.mul_inv_mul_self]
    _ = f (g * h) * (f (g * h)⁻¹ * f (g * h) * f h⁻¹) := by simp only [mul_assoc]
    _ = f (g * h) * (f (g * h)⁻¹ * f ((g * h) * h⁻¹)) := by rw [hf.rel_left (g * h) h⁻¹]
    _ = (f (g * h) * f (g * h)⁻¹) * f g := by rw [mul_inv_cancel_right, ← mul_assoc]

private lemma eps_comm (hf : IsExelMap f) (g h : G) :
    (f g * f g⁻¹) * (f h * f h⁻¹) = (f h * f h⁻¹) * (f g * f g⁻¹) := by
  calc (f g * f g⁻¹) * (f h * f h⁻¹) = f g * (f g⁻¹ * (f h * f h⁻¹)) := mul_assoc _ _ _
    _ = f g * ((f (g⁻¹ * h) * f (g⁻¹ * h)⁻¹) * f g⁻¹) := by rw [hf.map_mul_eps g⁻¹ h]
    _ = (f g * (f (g⁻¹ * h) * f (g⁻¹ * h)⁻¹)) * f g⁻¹ := (mul_assoc _ _ _).symm
    _ = ((f (g * (g⁻¹ * h)) * f (g * (g⁻¹ * h))⁻¹) * f g) * f g⁻¹ := by
          rw [hf.map_mul_eps g (g⁻¹ * h)]
    _ = (f h * f h⁻¹) * (f g * f g⁻¹) := by rw [mul_inv_cancel_left, mul_assoc]

private def evalList (f : G → S) (l : List G) : S :=
  l.foldr (fun g acc ↦ (f g * f g⁻¹) * acc) (f 1)

private lemma one_mul_evalList (hf : IsExelMap f) (l : List G) :
    f 1 * evalList f l = evalList f l := by
  cases l with
  | nil => exact hf.mul_one_right 1
  | cons g t => simp only [evalList, List.foldr_cons, ← mul_assoc, hf.one_mul_left g]

private lemma evalList_mul_one (hf : IsExelMap f) (l : List G) :
    evalList f l * f 1 = evalList f l := by
  induction l with
  | nil => exact hf.mul_one_right 1
  | cons g t ih => simp only [evalList, List.foldr_cons, mul_assoc] at ih ⊢; rw [ih]

private lemma evalList_append (hf : IsExelMap f) (l₁ l₂ : List G) :
    evalList f (l₁ ++ l₂) = evalList f l₁ * evalList f l₂ := by
  induction l₁ with
  | nil => exact (hf.one_mul_evalList l₂).symm
  | cons g t ih =>
    change (f g * f g⁻¹) * evalList f (t ++ l₂) = ((f g * f g⁻¹) * evalList f t) * evalList f l₂
    rw [ih, ← mul_assoc]

private lemma eps_comm_evalList (hf : IsExelMap f) (g : G) (l : List G) :
    (f g * f g⁻¹) * evalList f l = evalList f l * (f g * f g⁻¹) := by
  induction l with
  | nil =>
    change (f g * f g⁻¹) * f 1 = f 1 * (f g * f g⁻¹)
    rw [mul_assoc, hf.mul_one_right g⁻¹, ← mul_assoc, hf.one_mul_left g]
  | cons h t ih =>
    change (f g * f g⁻¹) * ((f h * f h⁻¹) * evalList f t) =
      ((f h * f h⁻¹) * evalList f t) * (f g * f g⁻¹)
    rw [← mul_assoc, hf.eps_comm g h, mul_assoc, ih, ← mul_assoc]

private lemma evalList_comm (hf : IsExelMap f) (l₁ l₂ : List G) :
    evalList f l₁ * evalList f l₂ = evalList f l₂ * evalList f l₁ := by
  induction l₁ with
  | nil => exact (hf.one_mul_evalList l₂).trans (hf.evalList_mul_one l₂).symm
  | cons g t ih =>
    change ((f g * f g⁻¹) * evalList f t) * evalList f l₂ =
      evalList f l₂ * ((f g * f g⁻¹) * evalList f t)
    rw [mul_assoc, ih, ← mul_assoc, hf.eps_comm_evalList g l₂, mul_assoc]

private lemma eps_mul_evalList_of_mem (hf : IsExelMap f) {g : G} {l : List G} (hg : g ∈ l) :
    (f g * f g⁻¹) * evalList f l = evalList f l := by
  induction l with
  | nil => cases hg
  | cons h t ih =>
    change (f g * f g⁻¹) * ((f h * f h⁻¹) * evalList f t) = (f h * f h⁻¹) * evalList f t
    rcases List.mem_cons.mp hg with rfl | hgt
    · rw [← mul_assoc, ← mul_assoc (f g * f g⁻¹), hf.mul_inv_mul_self]
    · rw [← mul_assoc, hf.eps_comm g h, mul_assoc, ih hgt]

private lemma evalList_mul_eq_of_subset (hf : IsExelMap f) {l₁ l₂ : List G}
    (hsub : ∀ a ∈ l₁, a = 1 ∨ a ∈ l₂) : evalList f l₁ * evalList f l₂ = evalList f l₂ := by
  induction l₁ with
  | nil => exact hf.one_mul_evalList l₂
  | cons g t ih =>
    change ((f g * f g⁻¹) * evalList f t) * evalList f l₂ = evalList f l₂
    rw [mul_assoc, ih (fun a ha ↦ hsub a (List.mem_cons_of_mem g ha))]
    rcases hsub g List.mem_cons_self with rfl | hmem
    · rw [inv_one, hf.mul_one_right 1, hf.one_mul_evalList]
    · exact hf.eps_mul_evalList_of_mem hmem

private lemma evalList_eq_of_mem_iff (hf : IsExelMap f) {l₁ l₂ : List G}
    (hiff : ∀ a : G, (a = 1 ∨ a ∈ l₁) ↔ (a = 1 ∨ a ∈ l₂)) : evalList f l₁ = evalList f l₂ := by
  calc evalList f l₁
      = evalList f l₂ * evalList f l₁ :=
        (hf.evalList_mul_eq_of_subset fun a ha ↦ (hiff a).mpr (Or.inr ha)).symm
    _ = evalList f l₁ * evalList f l₂ := hf.evalList_comm l₂ l₁
    _ = evalList f l₂ := hf.evalList_mul_eq_of_subset fun a ha ↦ (hiff a).mp (Or.inr ha)

private lemma map_mul_evalList (hf : IsExelMap f) (g : G) (l : List G) :
    f g * evalList f l = evalList f (l.map (g * ·)) * f g := by
  induction l with
  | nil => exact (hf.mul_one_right g).trans (hf.one_mul_left g).symm
  | cons h t ih =>
    change f g * ((f h * f h⁻¹) * evalList f t) =
      ((f (g * h) * f (g * h)⁻¹) * evalList f (t.map (g * ·))) * f g
    rw [← mul_assoc, hf.map_mul_eps g h, mul_assoc, ih, ← mul_assoc]

private lemma quot_liftOn_eq_evalList (hf : IsExelMap f) (A : Finset G) (l : List G)
    {hresp : ∀ l₁ l₂ : List G, l₁.Perm l₂ →
      l₁.foldr (fun g acc ↦ (f g * f g⁻¹) * acc) (f 1) =
        l₂.foldr (fun g acc ↦ (f g * f g⁻¹) * acc) (f 1)}
    (hiff : ∀ a : G, (a = 1 ∨ a ∈ A) ↔ (a = 1 ∨ a ∈ l)) :
    Quot.liftOn A.val (fun m ↦ m.foldr (fun g acc ↦ (f g * f g⁻¹) * acc) (f 1)) hresp =
      evalList f l := by
  obtain ⟨k, hk⟩ := Quot.exists_rep A.val; rw [← hk]
  exact hf.evalList_eq_of_mem_iff fun a ↦ by have ha := hiff a; rwa [Finset.mem_def, ← hk] at ha

end IsExelMap

/-- A map $f : G \to M$ into a monoid $M$ is a *unital Exel map* if `IsExelMap f` and `f 1 = 1`. -/
def IsUnitalExelMap {M : Type*} [Monoid M] (f : G → M) : Prop := IsExelMap f ∧ f 1 = 1

/-- Definitional unfolding of `ExelMonoid.IsUnitalExelMap`. -/
lemma isUnitalExelMap_def {M : Type*} [Monoid M] (f : G → M) :
    IsUnitalExelMap f = (IsExelMap f ∧ f 1 = 1) := rfl

/-- Characterization of `ExelMonoid.IsUnitalExelMap`. -/
@[simp, grind =] theorem isUnitalExelMap_iff {M : Type*} [Monoid M] {f : G → M} :
    IsUnitalExelMap f ↔ IsExelMap f ∧ f 1 = 1 := Iff.rfl

/-- Unital Exel maps satisfy `(S3)` automatically, reducing to `f 1 = 1`, `(S1)`, and `(S2)`. -/
theorem isUnitalExelMap_iff_rel {M : Type*} [Monoid M] {f : G → M} :
    IsUnitalExelMap f ↔
      f 1 = 1 ∧ (∀ g h : G, f g⁻¹ * f g * f h = f g⁻¹ * f (g * h)) ∧
        (∀ g h : G, f g * f h * f h⁻¹ = f (g * h) * f h⁻¹) :=
  ⟨fun ⟨⟨h1, h2, _⟩, hone⟩ ↦ ⟨hone, h1, h2⟩,
    fun ⟨hone, h1, h2⟩ ↦ ⟨⟨h1, h2, fun _ ↦ by rw [hone, mul_one]⟩, hone⟩⟩

/-- Universal semigroup homomorphism `ExelMonoid G →ₙ* S` extending an Exel map `f : G → S`. -/
def lift {S : Type*} [Semigroup S] (f : G → S) (hf : IsExelMap f) : ExelMonoid G →ₙ* S where
  toFun x :=
    Quot.liftOn x.subset.val (fun l ↦ l.foldr (fun g acc ↦ (f g * f g⁻¹) * acc) (f 1))
      (by intro _ _ h; exact IsExelMap.evalList_eq_of_mem_iff hf fun _ ↦ or_congr_right h.mem_iff) *
      f x.val
  map_mul' x y := by
    obtain ⟨l₁, hl₁⟩ := exists_list_subset x.subset
    obtain ⟨l₂, hl₂⟩ := exists_list_subset y.subset
    let E := IsExelMap.evalList f; let L := l₁ ++ l₂.map (x.val * ·)
    have hxy_iff : ∀ a : G, (a = 1 ∨ a ∈ (x * y).subset) ↔ (a = 1 ∨ a ∈ L) := fun a ↦ by
      have hmap : (∃ b ∈ y.subset, x.val * b = a) ↔ x.val⁻¹ * a ∈ y.subset :=
        ⟨fun ⟨b, hb, hba⟩ ↦ by simpa only [← hba, inv_mul_cancel_left] using hb,
          fun hm ↦ ⟨x.val⁻¹ * a, hm, mul_inv_cancel_left x.val a⟩⟩
      simp only [L, mem_mul_subset_iff, List.mem_append, List.mem_map, hl₁, hl₂, hmap]
    have habs : E L * (f x.val * f x.val⁻¹) = E L := by
      rw [← IsExelMap.eps_comm_evalList hf]
      exact IsExelMap.eps_mul_evalList_of_mem hf
        (List.mem_append_left _ ((hl₁ x.val).mpr x.val_mem))
    have hrel : (f x.val * f x.val⁻¹) * (f x.val * f y.val) =
        (f x.val * f x.val⁻¹) * f (x.val * y.val) := by
      rw [mul_assoc, ← mul_assoc (f x.val⁻¹), hf.rel_left, ← mul_assoc]
    rw [mul_val, hf.quot_liftOn_eq_evalList (x * y).subset L hxy_iff,
      hf.quot_liftOn_eq_evalList x.subset l₁ fun a ↦ or_congr_right (hl₁ a).symm,
      hf.quot_liftOn_eq_evalList y.subset l₂ fun a ↦ or_congr_right (hl₂ a).symm]
    symm
    calc (E l₁ * f x.val) * (E l₂ * f y.val)
        = E l₁ * (f x.val * E l₂) * f y.val := by simp only [mul_assoc]
      _ = (E l₁ * E (l₂.map (x.val * ·))) * (f x.val * f y.val) := by
            rw [IsExelMap.map_mul_evalList hf]; simp only [E, mul_assoc]
      _ = (E L * (f x.val * f x.val⁻¹)) * (f x.val * f y.val) := by
            rw [← IsExelMap.evalList_append hf, habs]
      _ = (E L * (f x.val * f x.val⁻¹)) * f (x.val * y.val) := by rw [mul_assoc, hrel, ← mul_assoc]
      _ = E L * f (x.val * y.val) := by rw [habs]

/-- Evaluation of `ExelMonoid.lift` on a generator `of g`. -/
@[simp, grind =] theorem lift_of {S : Type*} [Semigroup S] (f : G → S) (hf : IsExelMap f)
    (g : G) : lift f hf (of g) = f g := by
  dsimp only [lift, MulHom.coe_mk]
  rw [hf.quot_liftOn_eq_evalList (of g).subset [g] fun _ ↦ by
    simp only [mem_subset_of_iff, List.mem_singleton]; tauto, val_of]
  change ((f g * f g⁻¹) * f 1) * f g = f g
  rw [mul_assoc, hf.one_mul_left g, hf.mul_inv_mul_self g]

/-- Evaluation of `ExelMonoid.lift` on `1`. -/
@[simp, grind =] theorem lift_one {S : Type*} [Semigroup S] (f : G → S) (hf : IsExelMap f) :
    lift f hf 1 = f 1 := by rw [← of_one, lift_of]

/-- Evaluation of `ExelMonoid.lift` on a generating idempotent `gamma g`. -/
@[simp, grind =] theorem lift_gamma {S : Type*} [Semigroup S] (f : G → S) (hf : IsExelMap f)
    (g : G) : lift f hf (gamma g) = f g * f g⁻¹ := by rw [gamma_def, map_mul, lift_of, lift_of]

/-- Extensionality for semigroup homomorphisms out of `ExelMonoid G` via generators `of g`. -/
@[ext] theorem hom_ext {S : Type*} [Semigroup S] {φ ψ : ExelMonoid G →ₙ* S}
    (h : ∀ g : G, φ (of g) = ψ (of g)) : φ = ψ := by
  refine DFunLike.ext φ ψ fun x ↦ ?_
  have hgamma : ∀ g : G, φ (gamma g) = ψ (gamma g) := fun g ↦ by
    rw [gamma_def, map_mul, map_mul, h g, h g⁻¹]
  have hlist : ∀ (l : List G) (g : G),
      φ (listGammaProd l * of g) = ψ (listGammaProd l * of g) := fun l g ↦ by
    induction l with
    | nil => simp only [listGammaProd_nil, one_mul, h g]
    | cons a t ih =>
      rw [listGammaProd_cons, mul_assoc, map_mul φ, hgamma a, ih, ← map_mul ψ]
  obtain ⟨l, hl⟩ := exists_list_subset x.subset
  have hx : x = listGammaProd l * of x.val := ExelMonoid.ext (Finset.ext fun _ ↦ by
    rw [mem_mul_subset_iff, val_listGammaProd, inv_one, one_mul, mem_listGammaProd_subset_iff,
      mem_subset_of_iff, hl]
    exact ⟨fun ha ↦ Or.inl (Or.inr ha), fun hm ↦ by
      rcases hm with (rfl | ha) | (rfl | rfl); exacts [x.one_mem, ha, x.one_mem, x.val_mem]⟩)
    (by rw [mul_val, val_listGammaProd, val_of, one_mul])
  rw [hx]; exact hlist l x.val

/-- Extensionality for monoid homomorphisms out of `ExelMonoid G`. -/
@[ext] theorem monoidHom_ext {M : Type*} [Monoid M] {φ ψ : ExelMonoid G →* M}
    (h : ∀ g : G, φ (of g) = ψ (of g)) : φ = ψ :=
  DFunLike.ext φ ψ fun x ↦ DFunLike.congr_fun (hom_ext (φ := φ.toMulHom) (ψ := ψ.toMulHom) h) x

/-- Universal monoid homomorphism `ExelMonoid G →* M` extending a unital Exel map `f : G → M`. -/
def liftMonoidHom {M : Type*} [Monoid M] (f : G → M) (hf : IsExelMap f) (h1 : f 1 = 1) :
    ExelMonoid G →* M where
  toMulHom := lift f hf
  map_one' := (lift_one f hf).trans h1

/-- Evaluation of `ExelMonoid.liftMonoidHom` on `of g`. -/
@[simp, grind =] theorem liftMonoidHom_of {M : Type*} [Monoid M] (f : G → M) (hf : IsExelMap f)
    (h1 : f 1 = 1) (g : G) : liftMonoidHom f hf h1 (of g) = f g := lift_of f hf g

/-- Evaluation of `ExelMonoid.liftMonoidHom` on `gamma g`. -/
@[simp, grind =] theorem liftMonoidHom_gamma {M : Type*} [Monoid M] (f : G → M) (hf : IsExelMap f)
    (h1 : f 1 = 1) (g : G) : liftMonoidHom f hf h1 (gamma g) = f g * f g⁻¹ := lift_gamma f hf g

/-- Every semigroup homomorphism `ExelMonoid G →ₙ* S` into an inverse semigroup preserves `star`. -/
theorem map_star {S : Type*} [InverseSemigroup S] (φ : ExelMonoid G →ₙ* S) (x : ExelMonoid G) :
    φ (star x) = star (φ x) := InverseSemigroup.map_star φ x

/-- `ExelMonoid.lift` into an inverse semigroup automatically preserves `star`. -/
theorem lift_star {S : Type*} [InverseSemigroup S] (f : G → S) (hf : IsExelMap f)
    (x : ExelMonoid G) : lift f hf (star x) = star (lift f hf x) := map_star (lift f hf) x

end ExelMaps

section UniversalEquivs

/-- Universal property of `ExelMonoid G` for semigroups: Exel maps `G → S` correspond canonically
to semigroup homomorphisms `ExelMonoid G →ₙ* S`. -/
noncomputable def liftEquiv (G : Type*) [Group G] (S : Type*) [Semigroup S] :
    {f : G → S // IsExelMap f} ≃ (ExelMonoid G →ₙ* S) where
  toFun f := lift f.1 f.2
  invFun φ := ⟨φ ∘ of, IsExelMap.of_mulHom φ⟩
  left_inv f := Subtype.ext (funext fun g ↦ lift_of f.1 f.2 g)
  right_inv φ := hom_ext fun g ↦ lift_of (φ ∘ of) (IsExelMap.of_mulHom φ) g

/-- Forward evaluation of `ExelMonoid.liftEquiv`. -/
@[simp, grind =] lemma liftEquiv_apply {G : Type*} [Group G] {S : Type*} [Semigroup S]
    (f : {f : G → S // IsExelMap f}) : liftEquiv G S f = lift f.1 f.2 := rfl

/-- Inverse evaluation of `ExelMonoid.liftEquiv`. -/
@[simp, grind =] lemma liftEquiv_symm_apply {G : Type*} [Group G] {S : Type*} [Semigroup S]
    (φ : ExelMonoid G →ₙ* S) (g : G) : ((liftEquiv G S).symm φ).1 g = φ (of g) := rfl

/-- Universal property of `ExelMonoid G` for monoids: unital Exel maps `G → M` correspond
canonically to monoid homomorphisms `ExelMonoid G →* M`. -/
noncomputable def liftMonoidHomEquiv (G : Type*) [Group G] (M : Type*) [Monoid M] :
    {f : G → M // IsExelMap f ∧ f 1 = 1} ≃ (ExelMonoid G →* M) where
  toFun f := liftMonoidHom f.1 f.2.1 f.2.2
  invFun φ := ⟨φ ∘ of, IsExelMap.of_mulHom φ.toMulHom, by
    change φ (of 1) = 1; rw [of_one, map_one]⟩
  left_inv f := Subtype.ext (funext fun g ↦ liftMonoidHom_of f.1 f.2.1 f.2.2 g)
  right_inv φ := monoidHom_ext fun g ↦ liftMonoidHom_of _ _ _ g

/-- Forward evaluation of `ExelMonoid.liftMonoidHomEquiv`. -/
@[simp, grind =] lemma liftMonoidHomEquiv_apply {G : Type*} [Group G] {M : Type*} [Monoid M]
    (f : {f : G → M // IsExelMap f ∧ f 1 = 1}) :
    liftMonoidHomEquiv G M f = liftMonoidHom f.1 f.2.1 f.2.2 := rfl

/-- Inverse evaluation of `ExelMonoid.liftMonoidHomEquiv`. -/
@[simp, grind =] lemma liftMonoidHomEquiv_symm_apply {G : Type*} [Group G] {M : Type*} [Monoid M]
    (φ : ExelMonoid G →* M) (g : G) : ((liftMonoidHomEquiv G M).symm φ).1 g = φ (of g) := rfl

end UniversalEquivs

end ExelMonoid

/-! ### 3. Abstract Presentation `ExelPresentation G` and Isomorphism with `ExelMonoid G` -/

section AbstractPresentation

/-- Exel's defining relations `(S1)–(S3)` on `FreeSemigroup G`. -/
inductive ExelRel (G : Type*) [Group G] : FreeSemigroup G → FreeSemigroup G → Prop
  | left (g h : G) : ExelRel G (FreeSemigroup.of g⁻¹ * FreeSemigroup.of g * FreeSemigroup.of h)
      (FreeSemigroup.of g⁻¹ * FreeSemigroup.of (g * h))
  | right (g h : G) : ExelRel G (FreeSemigroup.of g * FreeSemigroup.of h * FreeSemigroup.of h⁻¹)
      (FreeSemigroup.of (g * h) * FreeSemigroup.of h⁻¹)
  | mul_one (g : G) : ExelRel G (FreeSemigroup.of g * FreeSemigroup.of 1) (FreeSemigroup.of g)

/-- The congruence on `FreeSemigroup G` generated by Exel's defining relations `ExelRel G`. -/
def exelCon (G : Type*) [Group G] : Con (FreeSemigroup G) := conGen (ExelRel G)

/-- The abstract universal semigroup presentation `FreeSemigroup G / exelCon G`. -/
abbrev ExelPresentation (G : Type*) [Group G] : Type _ := (exelCon G).Quotient

namespace ExelPresentation
variable {G : Type*} [Group G]
/-- Canonical generator $[g] \in \mathrm{ExelPresentation}\,G$ corresponding to $g \in G$. -/
def of (g : G) : ExelPresentation G := (exelCon G).mkMulHom (FreeSemigroup.of g)

/-- Definitional unfolding of `ExelPresentation.of`. -/
lemma of_def (g : G) : of g = (exelCon G).mkMulHom (FreeSemigroup.of g) := rfl

/-- The canonical generators of `ExelPresentation G` satisfy Exel's relations `(S1)–(S3)`. -/
theorem isExelMap_of : ExelMonoid.IsExelMap (of (G := G)) :=
  ⟨fun g h ↦ Quotient.sound (ConGen.Rel.of _ _ (ExelRel.left g h)),
    fun g h ↦ Quotient.sound (ConGen.Rel.of _ _ (ExelRel.right g h)),
    fun g ↦ Quotient.sound (ConGen.Rel.of _ _ (ExelRel.mul_one g))⟩

/-- The element `[1]` is a left identity on all of `ExelPresentation G`. -/
theorem of_one_mul (x : ExelPresentation G) : of (1 : G) * x = x :=
  Con.induction_on x fun w ↦ FreeSemigroup.recOnMul w (isExelMap_of.one_mul_left ·) fun _ _ ih _ ↦
    by rw [Con.coe_mul, ← mul_assoc, ih]

/-- The element `[1]` is a right identity on all of `ExelPresentation G`. -/
theorem mul_of_one (x : ExelPresentation G) : x * of (1 : G) = x :=
  Con.induction_on x fun w ↦ FreeSemigroup.recOnMul w (isExelMap_of.mul_one_right ·) fun _ _ _ ih ↦
    by rw [Con.coe_mul, mul_assoc, ih]

/-- Universal lift `ExelPresentation G →ₙ* S` of any Exel map `f : G → S`. -/
def lift {S : Type*} [Semigroup S] (f : G → S) (hf : ExelMonoid.IsExelMap f) :
    ExelPresentation G →ₙ* S where
  toFun q := (exelCon G).liftOn q (FreeSemigroup.lift f) fun _ _ h ↦
    (Con.conGen_le (c := Con.ker (FreeSemigroup.lift f))).mpr (fun _ _ hab ↦ by
      cases hab with
      | left g h => simp only [Con.ker_rel, map_mul, FreeSemigroup.lift_of, hf.rel_left g h]
      | right g h => simp only [Con.ker_rel, map_mul, FreeSemigroup.lift_of, hf.rel_right g h]
      | mul_one g => simp only [Con.ker_rel, map_mul, FreeSemigroup.lift_of, hf.mul_one_right g]) h
  map_mul' q₁ q₂ := Con.induction_on₂ q₁ q₂ fun _ _ ↦ map_mul (FreeSemigroup.lift f) _ _

/-- Evaluation of `ExelPresentation.lift` on a generator `of g`. -/
@[simp, grind =] theorem lift_of {S : Type*} [Semigroup S] (f : G → S)
    (hf : ExelMonoid.IsExelMap f) (g : G) : lift f hf (of g) = f g := rfl

/-- Extensionality for semigroup homomorphisms out of `ExelPresentation G`. -/
@[ext] theorem hom_ext {S : Type*} [Semigroup S] {φ ψ : ExelPresentation G →ₙ* S}
    (h : ∀ g : G, φ (of g) = ψ (of g)) : φ = ψ :=
  DFunLike.ext φ ψ fun q ↦ Con.induction_on q fun w ↦
    FreeSemigroup.recOnMul w h fun _ _ ih1 ih2 ↦ by rw [Con.coe_mul, map_mul, map_mul, ih1, ih2]
end ExelPresentation

/-- Canonical multiplicative isomorphism `ExelPresentation G ≃* ExelMonoid G` identifying the
abstract presentation by generators and Exel's three relations `(S1)–(S3)` with `ExelMonoid G`. -/
noncomputable def exelPresentationMulEquiv (G : Type*) [Group G] :
    ExelPresentation G ≃* ExelMonoid G :=
  let fwd := ExelPresentation.lift (G := G) ExelMonoid.of ExelMonoid.isExelMap_of
  let bwd := ExelMonoid.lift (G := G) ExelPresentation.of ExelPresentation.isExelMap_of
  { toFun := fwd, invFun := bwd, map_mul' := fwd.map_mul',
    left_inv := fun x ↦ DFunLike.congr_fun (ExelPresentation.hom_ext (φ := bwd.comp fwd)
      (ψ := MulHom.id _) fun g ↦
        ExelMonoid.lift_of ExelPresentation.of ExelPresentation.isExelMap_of g) x,
    right_inv := fun x ↦ DFunLike.congr_fun (ExelMonoid.hom_ext (φ := fwd.comp bwd)
      (ψ := MulHom.id _) fun g ↦ by
        simp only [MulHom.comp_apply, MulHom.id_apply, fwd, bwd, ExelMonoid.lift_of,
          ExelPresentation.lift_of]) x }

/-- Forward evaluation of `exelPresentationMulEquiv` on a generator `ExelPresentation.of g`. -/
@[simp, grind =] theorem exelPresentationMulEquiv_of (G : Type*) [Group G] (g : G) :
    exelPresentationMulEquiv G (ExelPresentation.of g) = ExelMonoid.of g := rfl

/-- Inverse evaluation of `exelPresentationMulEquiv` on a generator `ExelMonoid.of g`. -/
@[simp, grind =] theorem exelPresentationMulEquiv_symm_of (G : Type*) [Group G] (g : G) :
    (exelPresentationMulEquiv G).symm (ExelMonoid.of g) = ExelPresentation.of g :=
  ExelMonoid.lift_of ExelPresentation.of ExelPresentation.isExelMap_of g

end AbstractPresentation

/-! ### 4. Bridge to `PartialMulAction G X` and `(PartialPerm X)ᵐᵒᵖ` (Exel Theorem 4.2) -/

namespace ExelMonoid

section PartialActionCorrespondence

variable {G X : Type*} [Group G]

/-- Unital Exel maps `G → (PartialPerm X)ᵐᵒᵖ` via `MulOpposite.op` match `IsExelPremorphism`. -/
theorem isExelMap_op_and_one_iff_isExelPremorphism {α : G → PartialPerm X} :
    (IsExelMap (fun g ↦ MulOpposite.op (α g)) ∧ α 1 = 1) ↔ IsExelPremorphism α := by
  constructor
  · rintro ⟨hf, h1⟩
    refine ⟨h1, fun g ↦ MulOpposite.op_injective (hf.map_inv_eq_star g), fun g h ↦ ?_⟩
    have hrel := hf.rel_right g h
    rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul] at hrel
    exact (mul_assoc _ _ _).trans (MulOpposite.op_injective hrel)
  · rintro ⟨h1, hinv, hmul⟩
    refine ⟨⟨fun g h ↦ ?_, fun g h ↦ ?_, fun g ↦ ?_⟩, h1⟩
    · rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul]
      apply congrArg MulOpposite.op
      have hstar := congrArg star (hmul h⁻¹ g⁻¹)
      have hstar_inv : ∀ k : G, star (α k⁻¹) = α k := fun k ↦ by rw [hinv k, star_star]
      have hstar_eq : ∀ k : G, star (α k) = α k⁻¹ := fun k ↦ (hinv k).symm
      simpa only [star_mul, hstar_inv, ← mul_inv_rev, hstar_eq, inv_inv, mul_assoc] using hstar
    · rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_mul]
      exact congrArg MulOpposite.op ((mul_assoc _ _ _).symm.trans (hmul g h))
    · dsimp only; rw [h1, MulOpposite.op_one, mul_one]

/-- When `α 1 = 1`, `IsExelMap (MulOpposite.op ∘ α)` is equivalent to `IsExelPremorphism α`. -/
theorem isExelMap_op_iff_isExelPremorphism {α : G → PartialPerm X} (h1 : α 1 = 1) :
    IsExelMap (fun g ↦ MulOpposite.op (α g)) ↔ IsExelPremorphism α := by
  rw [← isExelMap_op_and_one_iff_isExelPremorphism, and_iff_left h1]

/-- Every `θ : PartialMulAction G X` induces an Exel map `MulOpposite.op ∘ θ.toPartialPerm`. -/
theorem isExelMap_op_toPartialPerm (θ : PartialMulAction G X) :
    IsExelMap (fun g ↦ MulOpposite.op (θ.toPartialPerm g)) :=
  (isExelMap_op_iff_isExelPremorphism θ.toPartialPerm_one).mpr θ.isExelPremorphism_toPartialPerm

/-- `MulOpposite.op (θ.toPartialPerm 1) = 1` for every partial group action `θ`. -/
@[grind =] theorem op_toPartialPerm_one (θ : PartialMulAction G X) :
    MulOpposite.op (θ.toPartialPerm 1) = (1 : (PartialPerm X)ᵐᵒᵖ) := by
  rw [θ.toPartialPerm_one, MulOpposite.op_one]

end PartialActionCorrespondence

section PartialActionEquivAndCounterexample

/-- **Exel's correspondence**: partial group actions of $G$ on $X$ are in canonical
bijection with unital monoid homomorphisms $\mathcal{S}(G) \to^* \mathcal{I}(X)^{\mathrm{op}}$. -/
noncomputable def partialMulActionEquivMonoidHom (G X : Type*) [Group G] :
    PartialMulAction G X ≃ (ExelMonoid G →* (PartialPerm X)ᵐᵒᵖ) where
  toFun θ := liftMonoidHom (fun g ↦ MulOpposite.op (θ.toPartialPerm g))
    (isExelMap_op_toPartialPerm θ) (op_toPartialPerm_one θ)
  invFun φ := PartialMulAction.ofExelPremorphism <|
    isExelMap_op_and_one_iff_isExelPremorphism.mp
      ⟨IsExelMap.of_mulHom φ.toMulHom,
        MulOpposite.op_injective (by
          change φ (of 1) = MulOpposite.op (1 : PartialPerm X)
          rw [of_one, map_one, MulOpposite.op_one])⟩
  left_inv θ := PartialMulAction.ext (funext fun g ↦ PEquiv.ext fun x ↦ by
    change (liftMonoidHom (fun k ↦ MulOpposite.op (θ.toPartialPerm k))
      (isExelMap_op_toPartialPerm θ) (op_toPartialPerm_one θ) (of g)).unop.toPEquiv x = θ.act g x
    rw [liftMonoidHom_of]; rfl)
  right_inv φ := monoidHom_ext fun g ↦ by rw [liftMonoidHom_of]; rfl

/-- Forward evaluation of `partialMulActionEquivMonoidHom` on a generator `of g`. -/
@[simp, grind =] theorem partialMulActionEquivMonoidHom_of {G X : Type*} [Group G]
    (θ : PartialMulAction G X) (g : G) :
    partialMulActionEquivMonoidHom G X θ (of g) = MulOpposite.op (θ.toPartialPerm g) :=
  liftMonoidHom_of (fun k ↦ MulOpposite.op (θ.toPartialPerm k))
    (isExelMap_op_toPartialPerm θ) (op_toPartialPerm_one θ) g

/-- Inverse evaluation of `partialMulActionEquivMonoidHom` recovers the underlying `PEquiv`. -/
@[simp, grind =] theorem partialMulActionEquivMonoidHom_symm_act {G X : Type*} [Group G]
    (φ : ExelMonoid G →* (PartialPerm X)ᵐᵒᵖ) (g : G) :
    ((partialMulActionEquivMonoidHom G X).symm φ).act g = (φ (of g)).unop.toPEquiv := rfl

/-- Inverse evaluation of `partialMulActionEquivMonoidHom` recovers `(φ (of g)).unop`. -/
@[simp, grind =] theorem partialMulActionEquivMonoidHom_symm_toPartialPerm {G X : Type*} [Group G]
    (φ : ExelMonoid G →* (PartialPerm X)ᵐᵒᵖ) (g : G) :
    ((partialMulActionEquivMonoidHom G X).symm φ).toPartialPerm g = (φ (of g)).unop := rfl

/-- Constant empty-domain semigroup homomorphism `ExelMonoid G →ₙ* (PartialPerm X)ᵐᵒᵖ`. -/
def constBotMulHom (G X : Type*) [Group G] : ExelMonoid G →ₙ* (PartialPerm X)ᵐᵒᵖ where
  toFun _ := MulOpposite.op ⟨⊥⟩
  map_mul' _ _ := MulOpposite.unop_injective <| PartialPerm.ext_mem_iff fun _ _ ↦ by
    simp only [PartialPerm.mem_unop_mul_iff, MulOpposite.unop_op, PEquiv.bot_apply,
      Option.not_mem_none, and_self, exists_false]

/-- Evaluation of `constBotMulHom`. -/
@[simp, grind =] lemma constBotMulHom_apply {G X : Type*} [Group G] (x : ExelMonoid G) :
    constBotMulHom G X x = MulOpposite.op ⟨⊥⟩ := rfl

/-- On any nonempty set `X`, `constBotMulHom G X` fails to preserve `1`. -/
theorem constBotMulHom_one_ne_one {G X : Type*} [Group G] [Nonempty X] :
    constBotMulHom G X 1 ≠ (1 : (PartialPerm X)ᵐᵒᵖ) := by
  intro h; obtain ⟨x⟩ := ‹Nonempty X›
  have hx := congrArg (fun f : PartialPerm X ↦ f.toPEquiv x) (MulOpposite.op_injective h)
  simp only [PartialPerm.toPEquiv_one, PEquiv.bot_apply, PEquiv.refl_apply, reduceCtorEq] at hx

/-- Whenever `Nonempty X`, `constBotMulHom G X` lies outside the range of `MonoidHom.toMulHom`,
showing that unitality cannot be dropped from Exel's correspondence. -/
theorem not_mem_range_toMulHom_constBotMulHom {G X : Type*} [Group G] [Nonempty X] :
    constBotMulHom G X ∉ Set.range
      (MonoidHom.toMulHom :
        (ExelMonoid G →* (PartialPerm X)ᵐᵒᵖ) → (ExelMonoid G →ₙ* (PartialPerm X)ᵐᵒᵖ)) := by
  rintro ⟨φ, hφ⟩
  exact constBotMulHom_one_ne_one (G := G) (X := X) (by rw [← hφ]; exact φ.map_one)

end PartialActionEquivAndCounterexample

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section NontrivialWitnesses

/-- Positive `[Nontrivial]` witness for `IsExelMap`: `ExelMonoid.of` on `Multiplicative ℤ`. -/
theorem isExelMap_of_multiplicative_int : IsExelMap (of (G := Multiplicative ℤ)) := isExelMap_of

/-- Negative `[Nontrivial]` witness for `IsExelMap`: a map on `Multiplicative ℤ` satisfying
`f 1 = 1` (and hence `(S3)`) that violates `(S1)`. -/
theorem not_isExelMap_step_multiplicative_int :
    ¬ IsExelMap (fun g : Multiplicative ℤ ↦ if g = 1 then 1 else Multiplicative.ofAdd (1 : ℤ)) := by
  intro hf
  have hrel := hf.rel_left (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (-1 : ℤ))
  have h1ne : Multiplicative.ofAdd (1 : ℤ) ≠ (1 : Multiplicative ℤ) := by decide
  have hm1ne : Multiplicative.ofAdd (-1 : ℤ) ≠ (1 : Multiplicative ℤ) := by decide
  have hinv : (Multiplicative.ofAdd (1 : ℤ))⁻¹ = Multiplicative.ofAdd (-1 : ℤ) := rfl
  have hprod : Multiplicative.ofAdd (1 : ℤ) * Multiplicative.ofAdd (-1 : ℤ) = 1 := by
    rw [← ofAdd_add]; rfl
  simp only [hinv, hprod, ↓reduceIte, h1ne, hm1ne] at hrel
  have hadd := congrArg Multiplicative.toAdd hrel
  simp only [toAdd_mul, toAdd_ofAdd, toAdd_one] at hadd; omega

/-- Concrete nontrivial unital monoid homomorphism induced by the non-global partial action
`PartialMulAction.zmodTwoFinThreePartialAction`. -/
noncomputable def zmodTwoFinThreeExelHom :
    ExelMonoid (Multiplicative (ZMod 2)) →*
      (PartialPerm PartialMulAction.finFourThreeSet)ᵐᵒᵖ :=
  partialMulActionEquivMonoidHom (Multiplicative (ZMod 2)) PartialMulAction.finFourThreeSet
    PartialMulAction.zmodTwoFinThreePartialAction

/-- `zmodTwoFinThreeExelHom` distinguishes `1` from `of (Multiplicative.ofAdd 1)`. -/
theorem zmodTwoFinThreeExelHom_ne_one :
    zmodTwoFinThreeExelHom (of (Multiplicative.ofAdd (1 : ZMod 2))) ≠ 1 := by
  intro h; apply PartialMulAction.not_isGlobal_zmodTwoFinThreePartialAction; intro g
  obtain ⟨g, rfl⟩ := Multiplicative.ofAdd.surjective g
  fin_cases g
  · exact PartialMulAction.zmodTwoFinThreePartialAction.dom_one
  · have hu : PartialMulAction.zmodTwoFinThreePartialAction.toPartialPerm
        (Multiplicative.ofAdd (1 : ZMod 2)) = 1 := by
      simpa only [zmodTwoFinThreeExelHom, partialMulActionEquivMonoidHom_of, MulOpposite.unop_op,
        MulOpposite.unop_one] using congrArg MulOpposite.unop h
    ext x
    have hact := congrArg (fun f : PartialPerm _ ↦ f.toPEquiv x) hu
    simp only [PartialMulAction.toPEquiv_toPartialPerm, PartialPerm.toPEquiv_one,
      PEquiv.refl_apply] at hact
    change x ∈ PartialMulAction.zmodTwoFinThreePartialAction.dom
      (Multiplicative.ofAdd (1 : ZMod 2)) ↔ x ∈ Set.univ
    simp only [PartialMulAction.mem_dom_iff, hact, Option.isSome_some, Set.mem_univ]

/-- Concrete non-unital `MulHom` witness on `Multiplicative ℤ` and `ℕ`. -/
theorem constBotMulHom_multiplicative_int_nat_ne_one :
    constBotMulHom (Multiplicative ℤ) ℕ 1 ≠ (1 : (PartialPerm ℕ)ᵐᵒᵖ) := constBotMulHom_one_ne_one

end NontrivialWitnesses

end ExelMonoid

end InverseSemigroup
