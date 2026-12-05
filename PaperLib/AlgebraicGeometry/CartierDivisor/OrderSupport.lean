module

public import PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Comparison

/-!
# Global Exactness, Effective Partial Order, Effective Ideals, and Support of Cartier Divisors

On an integral scheme $X$, we prove:
1. **Global exactness**: injectivity of $\Gamma(U, \mathcal{O}_X)^\times \to K(X)^\times$,
   $\mathrm{div}(f) = 0 \iff f \in \mathrm{im}(\Gamma(X, \mathcal{O}_X)^\times \to K(X)^\times)$,
   and $K(X)^\times / \Gamma(X, \mathcal{O}_X)^\times \simeq \mathrm{CaDiv}_{\mathrm{prin}}(X)$.
2. **Ordered group and subsheaf order-reflection**: ordered abelian group structure on
   $\mathrm{CaDiv}(X)$, monomorphisms $\mathcal{O}_X(D) \hookrightarrow \mathcal{O}_X(E)$, and
   $(\forall U,\, \Gamma(U, \mathcal{O}_X(D)) \subseteq \Gamma(U, \mathcal{O}_X(E))) \iff D \le E$.
3. **Effective Cartier ideal equivalence**: the monoid isomorphism between
   `IdealSheafData.effectiveCartierSubmonoid X` (imported from
   `PaperLib.AlgebraicGeometry.EffectiveCartierDivisor.Comparison`) and
   `CartierDivisor.effectiveSubmonoid X`.
4. **Triviality open and closed support**: dense open $U_{\mathrm{triv}}(D) \ni \eta$ with
   $D|_{U_{\mathrm{triv}}(D)} = 0$, closed support $\mathrm{Supp}(D) = V(\mathcal{I}_D)$,
   and witnesses on $\mathrm{Spec}\,\mathbb{Z}$.

## Main declarations

- `Scheme.regularUnitToFunctionField_injective`, `Scheme.principalCartierDivisor_eq_zero_iff`,
  `Scheme.CartierDivisor.quotientRegularUnitsAddEquivPrincipalSubgroup`.
- `Scheme.CartierDivisor.instPartialOrderCartierDivisor`, `Scheme.CartierDivisor.sheafHomOfLE`,
  `Scheme.CartierDivisor.sections_le_iff_le`, `Scheme.CartierDivisor.sections_eq_iff`.
- `Scheme.CartierDivisor.effectiveCartierSubmonoidMulEquiv`,
  `Scheme.CartierDivisor.effectiveCartierSubmonoidAddEquiv`.
- `Scheme.CartierDivisor.trivialOpen`, `Scheme.CartierDivisor.support`,
  `Scheme.CartierDivisor.IsEffective.support_eq_idealSheaf_support`,
  `Scheme.CartierDivisor.cartierDivTwoSpecInt`, `Scheme.CartierDivisor.cartierDivThreeSpecInt`.
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace

universe u

/-! ### Part 1: Global Four-Term Exact Sequence for Cartier Divisors -/

namespace TauCeti.AlgebraicGeometry.Scheme

noncomputable section

variable {X : Scheme.{u}} [IsIntegral X]

private lemma restrict_top_cartierDivisor (D : CartierDivisor X) : D |_ (⊤ : X.Opens) = D := by
  simp [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict]

/-- Over any nonempty open subset $U$ of an integral scheme $X$, the canonical homomorphism
$\Gamma(U, \mathcal{O}_X)^\times \to K(X)^\times$ is injective. -/
theorem regularUnitToFunctionField_injective (U : X.Opens) [Nonempty U] :
    Function.Injective (regularUnitToFunctionField X U) := by
  intro u v huv; ext
  have hval : ((regularUnitToFunctionField X U u : X.functionFieldˣ) : X.functionField) =
      regularUnitToFunctionField X U v := congrArg Units.val huv
  rw [regularUnitToFunctionField_apply, regularUnitToFunctionField_apply, Units.coe_map,
    Units.coe_map] at hval
  exact X.germToFunctionField_injective U hval

/-- A nonzero rational function $f \in K(X)^\times$ on an integral scheme $X$ has vanishing
principal Cartier divisor $\mathrm{div}(f) = 0$ if and only if $f$ comes from a global regular
unit in $\Gamma(X, \mathcal{O}_X)^\times$. -/
@[simp, grind =]
theorem principalCartierDivisor_eq_zero_iff (f : X.functionFieldˣ) :
    principalCartierDivisor X f = 0 ↔ f ∈ (regularUnitToFunctionField X ⊤).range := by
  constructor
  · intro hf
    have hres : (principalCartierDivisor X f) |_ (⊤ : X.Opens) =
        (principalCartierDivisor X 1) |_ (⊤ : X.Opens) := by rw [hf, principalCartierDivisor_one]
    rw [principalCartierDivisor_restrict, principalCartierDivisor_restrict,
      rationalUnitClass_eq_rationalUnitClass_iff] at hres
    obtain ⟨r, hr⟩ := hres
    exact ⟨r, by simpa only [mul_one] using hr⟩
  · rintro ⟨r, rfl⟩
    rw [regularUnitToFunctionField_apply]
    exact principalCartierDivisor_regularUnitToFunctionField X r

/-- An additively written rational unit $f \in K(X)^\times$ lies in the kernel of
`principalCartierDivisorAddHom X` iff $f$ belongs to the additive range of global regular units. -/
@[grind =]
theorem mem_ker_principalCartierDivisorAddHom_iff (f : Additive X.functionFieldˣ) :
    f ∈ (principalCartierDivisorAddHom X).ker ↔
      f ∈ Subgroup.toAddSubgroup (regularUnitToFunctionField X ⊤).range := by
  rw [AddMonoidHom.mem_ker, principalCartierDivisorAddHom_apply,
    principalCartierDivisor_eq_zero_iff, Additive.mem_toAddSubgroup]

variable (X) in
/-- **Exactness at $K(X)^\times$:** the kernel of $\mathrm{div} : K(X)^\times \to \mathrm{CaDiv}(X)$
is the subgroup of global regular units $\Gamma(X, \mathcal{O}_X)^\times$. -/
theorem ker_principalCartierDivisorAddHom :
    (principalCartierDivisorAddHom X).ker =
      Subgroup.toAddSubgroup (regularUnitToFunctionField X ⊤).range := by
  ext f; exact mem_ker_principalCartierDivisorAddHom_iff f

namespace CartierDivisor

/-- **Exactness at $\mathrm{CaDiv}(X)$:** the kernel of $\mathrm{CaDiv}(X) \to \mathrm{CaCl}(X)$ is
the subgroup of principal Cartier divisors. -/
theorem ker_divisorClass : (divisorClass (X := X)).ker = principalSubgroup X := by
  ext D; rw [AddMonoidHom.mem_ker, divisorClass_eq_zero_iff, mem_principalSubgroup]

variable (X) in
private def principalSubgroupRangeHom : Additive X.functionFieldˣ →+ principalSubgroup X where
  toFun f := ⟨principalCartierDivisor X f.toMul, mem_principalSubgroup.mpr ⟨f.toMul, rfl⟩⟩
  map_zero' := Subtype.ext (principalCartierDivisor_one X)
  map_add' f g := Subtype.ext (principalCartierDivisor_mul X f.toMul g.toMul)

variable (X) in
private lemma principalSubgroupRangeHom_surjective :
    Function.Surjective (principalSubgroupRangeHom X) := fun ⟨_, hD⟩ ↦ by
  obtain ⟨f, rfl⟩ := mem_principalSubgroup.mp hD; exact ⟨Additive.ofMul f, rfl⟩

variable (X) in
private lemma ker_principalSubgroupRangeHom :
    Subgroup.toAddSubgroup (regularUnitToFunctionField X ⊤).range =
      (principalSubgroupRangeHom X).ker := by
  ext f
  rw [← mem_ker_principalCartierDivisorAddHom_iff, AddMonoidHom.mem_ker, AddMonoidHom.mem_ker,
    Subtype.ext_iff, principalCartierDivisorAddHom_apply]
  rfl

variable (X) in
/-- **Canonical isomorphism $K(X)^\times / \Gamma(X, \mathcal{O}_X)^\times \simeq
\mathrm{CaDiv}_{\mathrm{prin}}(X)$.** -/
def quotientRegularUnitsAddEquivPrincipalSubgroup :
    (Additive X.functionFieldˣ ⧸ Subgroup.toAddSubgroup (regularUnitToFunctionField X ⊤).range) ≃+
      principalSubgroup X :=
  QuotientAddGroup.liftEquiv (Subgroup.toAddSubgroup (regularUnitToFunctionField X ⊤).range)
    (principalSubgroupRangeHom_surjective X) (ker_principalSubgroupRangeHom X)

/-- Definitional unfolding of `quotientRegularUnitsAddEquivPrincipalSubgroup` on classes. -/
theorem quotientRegularUnitsAddEquivPrincipalSubgroup_def (f : Additive X.functionFieldˣ) :
    quotientRegularUnitsAddEquivPrincipalSubgroup X (QuotientAddGroup.mk f) =
      ⟨principalCartierDivisor X f.toMul, mem_principalSubgroup.mpr ⟨f.toMul, rfl⟩⟩ :=
  QuotientAddGroup.liftEquiv_mk _ (principalSubgroupRangeHom_surjective X)
    (ker_principalSubgroupRangeHom X) f

/-- Evaluation of `quotientRegularUnitsAddEquivPrincipalSubgroup` on a quotient class. -/
@[simp, grind =]
lemma quotientRegularUnitsAddEquivPrincipalSubgroup_apply (f : Additive X.functionFieldˣ) :
    quotientRegularUnitsAddEquivPrincipalSubgroup X (QuotientAddGroup.mk f) =
      ⟨principalCartierDivisor X f.toMul, mem_principalSubgroup.mpr ⟨f.toMul, rfl⟩⟩ :=
  quotientRegularUnitsAddEquivPrincipalSubgroup_def f

/-- Evaluation of `(quotientRegularUnitsAddEquivPrincipalSubgroup X).symm` on a principal
Cartier divisor. -/
@[simp, grind =]
lemma quotientRegularUnitsAddEquivPrincipalSubgroup_symm_apply (f : X.functionFieldˣ)
    (hf : principalCartierDivisor X f ∈ principalSubgroup X) :
    (quotientRegularUnitsAddEquivPrincipalSubgroup X).symm ⟨principalCartierDivisor X f, hf⟩ =
      QuotientAddGroup.mk (Additive.ofMul f) := by
  apply (quotientRegularUnitsAddEquivPrincipalSubgroup X).injective
  rw [AddEquiv.apply_symm_apply, quotientRegularUnitsAddEquivPrincipalSubgroup_apply]; rfl

/-! ### Part 2: Partial Order, Ordered Abelian Group, and Subsheaf Order-Reflection -/

/-- Effective partial-order relation on Cartier divisors: $D \le E$ when $E - D$ is effective. -/
instance instLECartierDivisor : LE (CartierDivisor X) where le D E := (E - D).IsEffective

/-- Definitional characterization of `D ≤ E` on `CartierDivisor X`. -/
theorem le_def {D E : CartierDivisor X} : D ≤ E ↔ (E - D).IsEffective := by rfl

/-- A Cartier divisor $D$ satisfies $0 \le D$ if and only if $D$ is effective. -/
@[simp, grind =]
theorem nonneg_iff_isEffective {D : CartierDivisor X} : 0 ≤ D ↔ D.IsEffective := by
  rw [le_def, sub_zero]

/-- A Cartier divisor $D$ satisfies $D \le 0$ if and only if $-D$ is effective. -/
@[simp, grind =]
theorem nonpos_iff_isEffective_neg {D : CartierDivisor X} : D ≤ 0 ↔ (-D).IsEffective := by
  rw [le_def, zero_sub]

/-- **Antisymmetry of effectivity:** if both $D$ and $-D$ are effective Cartier divisors on an
integral scheme $X$, then $D = 0$. -/
theorem eq_zero_of_isEffective_of_isEffective_neg {D : CartierDivisor X}
    (h₁ : D.IsEffective) (h₂ : (-D).IsEffective) : D = 0 := by
  refine TopCat.Presheaf.IsSheaf.section_ext (cartierDivisorSheaf X).property fun x _ ↦ ?_
  obtain ⟨f, hf⟩ := D.exists_isLocalEquationAt x
  obtain ⟨V, hxV, hV⟩ := isLocalEquationAt_iff.mp hf
  let _ : Nonempty V := ⟨⟨x, hxV⟩⟩
  obtain ⟨a, ha⟩ := (mem_sections_iff_of_rationalUnitClass_eq le_rfl hV).mp
    (isEffective_iff_toRationalFunctions_mem_sections.mp h₁ V 1)
  obtain ⟨b, hb⟩ := (mem_sections_iff_of_rationalUnitClass_eq le_rfl
    (rationalUnitClass_inv_eq_neg_of_eq hV)).mp
      (isEffective_iff_toRationalFunctions_mem_sections.mp h₂ V 1)
  rw [rationalFunctionsEquiv_toRationalFunctions_app, map_one, mul_one] at ha hb
  have hab : a * b = 1 := X.germToFunctionField_injective V <| by
    rw [map_mul, ha, hb, Units.mul_inv, map_one]
  let u : Γ(X, V)ˣ := ⟨a, b, hab, mul_comm b a ▸ hab⟩
  refine ⟨V, le_top, hxV, ?_⟩
  change D |_ V = (0 : CartierDivisor X) |_ V
  rw [← hV, ← (Units.ext ha : Units.map (X.germToFunctionField V).hom u = f),
    rationalUnitClass_germToFunctionField_eq_zero]
  simp [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict]

/-- **Partial order on Cartier divisors** induced by the submonoid of effective Cartier divisors. -/
instance instPartialOrderCartierDivisor : PartialOrder (CartierDivisor X) where
  le := (· ≤ ·)
  le_refl D := by rw [le_def, sub_self]; exact isEffective_zero
  le_trans D E F hDE hEF := by
    rw [le_def] at hDE hEF ⊢; exact (show F - D = (F - E) + (E - D) by abel) ▸ hEF.add hDE
  le_antisymm D E hDE hED := by
    rw [le_def] at hDE hED
    exact (sub_eq_zero.mp
      (eq_zero_of_isEffective_of_isEffective_neg hDE ((neg_sub E D).symm ▸ hED))).symm

/-- **Ordered abelian group structure on Cartier divisors:** addition is monotone. -/
instance instIsOrderedAddMonoidCartierDivisor : IsOrderedAddMonoid (CartierDivisor X) where
  add_le_add_left D E hDE C := by
    rw [le_def] at hDE ⊢; exact (show E + C - (D + C) = E - D by abel) ▸ hDE

/-- Monotonicity of rational section submodules: $D \le E \implies \Gamma(U, \mathcal{O}_X(D))
\subseteq \Gamma(U, \mathcal{O}_X(E))$. -/
theorem sections_mono {D E : CartierDivisor X} (h : D ≤ E) (U : X.Opens) :
    D.sections U ≤ E.sections U := fun s hs ↦ mem_sections_iff_exists.mpr fun x hx ↦ by
  let _ : Nonempty U := ⟨⟨x, hx⟩⟩
  obtain ⟨f, hf, hfs⟩ := mem_sections_iff_exists.mp hs x hx
  obtain ⟨g, hg, hgreg⟩ := isEffective_iff_exists.mp h x
  refine ⟨g * f, sub_add_cancel E D ▸ hg.mul hf, ?_⟩
  rw [Units.val_mul, mul_assoc]; exact Subring.mul_mem _ hgreg hfs

/-- The canonical inclusion $\mathcal{O}_X(D) \hookrightarrow \mathcal{O}_X(E)$ for $D \le E$. -/
def sheafHomOfLE {D E : CartierDivisor X} (h : D ≤ E) : D.sheaf ⟶ E.sheaf :=
  E.sheafLift D.sheafι fun U s ↦ sections_mono h U (D.sheafι_app_mem U s)

/-- Definitional unfolding of `sheafHomOfLE`. -/
theorem sheafHomOfLE_def {D E : CartierDivisor X} (h : D ≤ E) :
    sheafHomOfLE h = E.sheafLift D.sheafι fun U s ↦ sections_mono h U (D.sheafι_app_mem U s) := by
  rfl

/-- Composing `sheafHomOfLE h` with $\mathcal{O}_X(E) \hookrightarrow \mathcal{K}_X$ recovers
$\mathcal{O}_X(D) \hookrightarrow \mathcal{K}_X$. -/
@[simp, reassoc]
lemma sheafHomOfLE_ι {D E : CartierDivisor X} (h : D ≤ E) :
    sheafHomOfLE h ≫ E.sheafι = D.sheafι := E.sheafLift_ι _ _

/-- Section-level compatibility of `sheafHomOfLE h` with the embeddings into $\mathcal{K}_X$. -/
@[simp]
lemma sheafι_app_sheafHomOfLE {D E : CartierDivisor X} (h : D ≤ E) (U : X.Opens)
    (s : Γ(D.sheaf, U)) :
    Scheme.Modules.Hom.app E.sheafι U (Scheme.Modules.Hom.app (sheafHomOfLE h) U s) =
      Scheme.Modules.Hom.app D.sheafι U s := E.sheafι_app_sheafLift _ _ U s

/-- For $D \le E$, `sheafHomOfLE h` is a monomorphism of $\mathcal{O}_X$-modules. -/
instance instMonoSheafHomOfLE {D E : CartierDivisor X} (h : D ≤ E) : Mono (sheafHomOfLE h) :=
  mono_of_mono_fac (sheafHomOfLE_ι h)

/-- Reflexivity of `sheafHomOfLE`: the morphism for $D \le D$ is the identity. -/
@[simp]
lemma sheafHomOfLE_refl (D : CartierDivisor X) : sheafHomOfLE (le_refl D) = 𝟙 D.sheaf := by
  rw [← cancel_mono D.sheafι, sheafHomOfLE_ι, Category.id_comp]

/-- Functoriality of `sheafHomOfLE` along a chain $D \le E \le F$. -/
@[simp, reassoc]
lemma sheafHomOfLE_trans {D E F : CartierDivisor X} (h₁ : D ≤ E) (h₂ : E ≤ F) :
    sheafHomOfLE h₁ ≫ sheafHomOfLE h₂ = sheafHomOfLE (h₁.trans h₂) := by
  rw [← cancel_mono F.sheafι, Category.assoc, sheafHomOfLE_ι, sheafHomOfLE_ι, sheafHomOfLE_ι]

/-- **Order-reflection of rational section subsheaves:** $\Gamma(U, \mathcal{O}_X(D)) \subseteq
\Gamma(U, \mathcal{O}_X(E))$ for all opens $U \subseteq X$ if and only if $D \le E$. -/
theorem sections_le_iff_le {D E : CartierDivisor X} :
    (∀ U : X.Opens, D.sections U ≤ E.sections U) ↔ D ≤ E := by
  refine ⟨fun hsec ↦ isEffective_iff_exists.mpr fun x ↦ ?_, fun h U ↦ sections_mono h U⟩
  obtain ⟨f, hf⟩ := D.exists_isLocalEquationAt x; obtain ⟨g, hg⟩ := E.exists_isLocalEquationAt x
  obtain ⟨V₁, hx₁, hV₁⟩ := isLocalEquationAt_iff.mp hf
  obtain ⟨V₂, hx₂, hV₂⟩ := isLocalEquationAt_iff.mp hg
  let _ : Nonempty V₁ := ⟨⟨x, hx₁⟩⟩; let _ : Nonempty V₂ := ⟨⟨x, hx₂⟩⟩
  let V : X.Opens := V₁ ⊓ V₂; have hxV : x ∈ V := ⟨hx₁, hx₂⟩; let _ : Nonempty V := ⟨⟨x, hxV⟩⟩
  have hfV := rationalUnitClass_eq_of_le (W := V) inf_le_left hV₁
  have hgV := rationalUnitClass_eq_of_le (W := V) inf_le_right hV₂
  have hinvD : (rationalFunctionsEquiv V).symm (f⁻¹ : X.functionField) ∈ D.sections V :=
    (mem_sections_iff_of_rationalUnitClass_eq le_rfl hfV).mpr ⟨1, by simp⟩
  have hreg := mem_sections.mp (hsec V hinvD) x hxV g
    (isLocalEquationAt_of_rationalUnitClass_eq hgV hxV)
  rw [LinearEquiv.apply_symm_apply] at hreg
  refine ⟨g * f⁻¹, sub_eq_add_neg E D ▸ hg.mul hf.inv, ?_⟩
  rwa [Units.val_mul, Units.val_inv_eq_inv_val]

/-- **Injectivity of $D \mapsto \mathcal{O}_X(D)$ on subsheaves:** two Cartier divisors have the
same rational sections over every open subset if and only if they are equal. -/
theorem sections_eq_iff {D E : CartierDivisor X} :
    (∀ U : X.Opens, D.sections U = E.sections U) ↔ D = E :=
  ⟨fun h ↦ le_antisymm (sections_le_iff_le.mp fun U ↦ (h U).le)
    (sections_le_iff_le.mp fun U ↦ (h U).ge), fun h _ ↦ h ▸ rfl⟩

end CartierDivisor

end

end TauCeti.AlgebraicGeometry.Scheme

/-! ### Part 3: Effective Cartier Ideal Submonoid and Monoid Equivalence -/

namespace TauCeti.AlgebraicGeometry.Scheme.CartierDivisor

noncomputable section

open _root_.AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} [IsIntegral X]

private lemma IsEffective.exists_affineOpen_localEquation_le {D : CartierDivisor X}
    (hD : D.IsEffective) (W : X.Opens) {x : X} (hxW : x ∈ W) :
    ∃ (U : X.affineOpens) (_ : U.1 ≤ W) (hxU : x ∈ U.1) (f : X.functionFieldˣ) (a : Γ(X, U)),
      let _ : Nonempty U.1 := ⟨⟨x, hxU⟩⟩
      a ≠ 0 ∧ Scheme.rationalUnitClass X U.1 (Additive.ofMul f) = D |_ U.1 ∧
        X.germToFunctionField U.1 a = f := by
  obtain ⟨f, hf, c, hc⟩ := isEffective_iff_exists.mp hD x
  obtain ⟨W₁, hxW₁, hW₁⟩ := isLocalEquationAt_iff.mp hf
  obtain ⟨W₂, hxW₂, a₀, rfl⟩ := X.presheaf.exists_germ_eq c
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (⟨⟨hxW, hxW₁⟩, hxW₂⟩ : x ∈ W ⊓ W₁ ⊓ W₂) (W ⊓ W₁ ⊓ W₂).isOpen
  let _ : Nonempty W₁ := ⟨⟨x, hxW₁⟩⟩; let _ : Nonempty U := ⟨⟨x, hxU⟩⟩
  have hUW₂ : U ≤ W₂ := hUW.trans inf_le_right
  set a : Γ(X, U) := X.presheaf.map (homOfLE hUW₂).op a₀
  have ha : X.germToFunctionField U a = f := by
    rw [← X.algebraMap_germ_eq_germToFunctionField hxU, ← hc]
    exact congrArg _ (X.presheaf.germ_res_apply (homOfLE hUW₂) x hxU a₀)
  exact ⟨⟨U, hU⟩, (hUW.trans inf_le_left).trans inf_le_left, hxU, f, a,
    fun h0 ↦ f.ne_zero (by rw [← ha, h0, map_zero]),
    rationalUnitClass_eq_of_le ((hUW.trans inf_le_left).trans inf_le_right) hW₁, ha⟩

variable (X) in
/-- **Multiplicative monoid isomorphism between effective Cartier ideal sheaves and effective
Cartier divisors** on an integral scheme $X$. -/
def effectiveCartierSubmonoidMulEquiv :
    effectiveCartierSubmonoid X ≃* Multiplicative (effectiveSubmonoid X) where
  toFun I := Multiplicative.ofAdd ⟨(mem_effectiveCartierSubmonoid_iff.mp I.2).toCartierDivisor,
    (mem_effectiveSubmonoid _).mpr
      (mem_effectiveCartierSubmonoid_iff.mp I.2).isEffective_toCartierDivisor⟩
  invFun D := ⟨((mem_effectiveSubmonoid _).mp (Multiplicative.toAdd D).2).idealSheaf,
    mem_effectiveCartierSubmonoid_iff.mpr
      ((mem_effectiveSubmonoid _).mp (Multiplicative.toAdd D).2).isEffectiveCartier_idealSheaf⟩
  left_inv I := Subtype.ext
    (mem_effectiveCartierSubmonoid_iff.mp I.2).idealSheaf_isEffective_toCartierDivisor
  right_inv D := Multiplicative.toAdd.injective <| Subtype.ext <|
    toCartierDivisor_isEffectiveCartier_idealSheaf
      ((mem_effectiveSubmonoid _).mp (Multiplicative.toAdd D).2)
  map_mul' I J := by
    have hI := mem_effectiveCartierSubmonoid_iff.mp I.2
    have hJ := mem_effectiveCartierSubmonoid_iff.mp J.2
    have hIJ := mem_effectiveCartierSubmonoid_iff.mp (I * J).2
    have hsum := hI.isEffective_toCartierDivisor.add hJ.isEffective_toCartierDivisor
    have heq : (I * J).1 = hsum.idealSheaf := by
      rw [hI.isEffective_toCartierDivisor.idealSheaf_add hJ.isEffective_toCartierDivisor,
        hI.idealSheaf_isEffective_toCartierDivisor,
        hJ.idealSheaf_isEffective_toCartierDivisor, Submonoid.coe_mul]
    exact Multiplicative.toAdd.injective <| Subtype.ext <|
      (IsEffectiveCartier.toCartierDivisor_congr hIJ hsum.isEffectiveCartier_idealSheaf heq).trans
        (toCartierDivisor_isEffectiveCartier_idealSheaf hsum)

/-- Definitional unfolding of `effectiveCartierSubmonoidMulEquiv`. -/
theorem effectiveCartierSubmonoidMulEquiv_def (I : effectiveCartierSubmonoid X) :
    effectiveCartierSubmonoidMulEquiv X I = Multiplicative.ofAdd
      ⟨(mem_effectiveCartierSubmonoid_iff.mp I.2).toCartierDivisor, (mem_effectiveSubmonoid _).mpr
        (mem_effectiveCartierSubmonoid_iff.mp I.2).isEffective_toCartierDivisor⟩ := by rfl

/-- Evaluation of `effectiveCartierSubmonoidMulEquiv` on an effective Cartier ideal sheaf. -/
@[simp, grind =]
lemma effectiveCartierSubmonoidMulEquiv_apply (I : effectiveCartierSubmonoid X) :
    effectiveCartierSubmonoidMulEquiv X I = Multiplicative.ofAdd
      ⟨(mem_effectiveCartierSubmonoid_iff.mp I.2).toCartierDivisor, (mem_effectiveSubmonoid _).mpr
        (mem_effectiveCartierSubmonoid_iff.mp I.2).isEffective_toCartierDivisor⟩ := by rfl

/-- Evaluation of `(effectiveCartierSubmonoidMulEquiv X).symm` on an effective Cartier
divisor. -/
@[simp, grind =]
lemma effectiveCartierSubmonoidMulEquiv_symm_apply (D : Multiplicative (effectiveSubmonoid X)) :
    (effectiveCartierSubmonoidMulEquiv X).symm D =
      ⟨((mem_effectiveSubmonoid _).mp (Multiplicative.toAdd D).2).idealSheaf,
        mem_effectiveCartierSubmonoid_iff.mpr ((mem_effectiveSubmonoid _).mp
          (Multiplicative.toAdd D).2).isEffectiveCartier_idealSheaf⟩ := by rfl

variable (X) in
/-- **Additive monoid isomorphism between effective Cartier ideal sheaves and effective Cartier
divisors** on an integral scheme $X$. -/
def effectiveCartierSubmonoidAddEquiv :
    Additive (effectiveCartierSubmonoid X) ≃+ effectiveSubmonoid X where
  toFun I := Multiplicative.toAdd (effectiveCartierSubmonoidMulEquiv X (Additive.toMul I))
  invFun D := Additive.ofMul ((effectiveCartierSubmonoidMulEquiv X).symm (Multiplicative.ofAdd D))
  left_inv I := Additive.toMul.injective ((effectiveCartierSubmonoidMulEquiv X).symm_apply_apply _)
  right_inv D := Multiplicative.ofAdd.injective
    ((effectiveCartierSubmonoidMulEquiv X).apply_symm_apply _)
  map_add' I J := by
    change Multiplicative.toAdd
      (effectiveCartierSubmonoidMulEquiv X (Additive.toMul I * Additive.toMul J)) = _
    rw [map_mul, toAdd_mul]

/-- Definitional unfolding of `effectiveCartierSubmonoidAddEquiv`. -/
theorem effectiveCartierSubmonoidAddEquiv_def (I : Additive (effectiveCartierSubmonoid X)) :
    effectiveCartierSubmonoidAddEquiv X I =
      ⟨(mem_effectiveCartierSubmonoid_iff.mp (Additive.toMul I).2).toCartierDivisor,
        (mem_effectiveSubmonoid _).mpr (mem_effectiveCartierSubmonoid_iff.mp
          (Additive.toMul I).2).isEffective_toCartierDivisor⟩ := by rfl

/-- Evaluation of `effectiveCartierSubmonoidAddEquiv` on an effective Cartier ideal sheaf. -/
@[simp, grind =]
lemma effectiveCartierSubmonoidAddEquiv_apply (I : Additive (effectiveCartierSubmonoid X)) :
    effectiveCartierSubmonoidAddEquiv X I =
      ⟨(mem_effectiveCartierSubmonoid_iff.mp (Additive.toMul I).2).toCartierDivisor,
        (mem_effectiveSubmonoid _).mpr (mem_effectiveCartierSubmonoid_iff.mp
          (Additive.toMul I).2).isEffective_toCartierDivisor⟩ := by rfl

/-- Evaluation of `(effectiveCartierSubmonoidAddEquiv X).symm` on an effective Cartier
divisor. -/
@[simp, grind =]
lemma effectiveCartierSubmonoidAddEquiv_symm_apply (D : effectiveSubmonoid X) :
    (effectiveCartierSubmonoidAddEquiv X).symm D = Additive.ofMul
      ⟨((mem_effectiveSubmonoid _).mp D.2).idealSheaf, mem_effectiveCartierSubmonoid_iff.mpr
        ((mem_effectiveSubmonoid _).mp D.2).isEffectiveCartier_idealSheaf⟩ := by rfl

/-! ### Part 4: Triviality Open Subset, Closed Support, and Non-Vacuity Witnesses -/

/-- Triviality open subset $U_{\mathrm{triv}}(D) = \bigcup \{U \subseteq X \mid D|_U = 0\}$. -/
def trivialOpen (D : CartierDivisor X) : X.Opens := sSup {U : X.Opens | D |_ U = 0}

/-- Definitional unfolding of `trivialOpen`. -/
theorem trivialOpen_def (D : CartierDivisor X) :
    D.trivialOpen = sSup {U : X.Opens | D |_ U = 0} := by rfl

/-- Closed support $\mathrm{Supp}(D) = X \setminus U_{\mathrm{triv}}(D)$ of a Cartier divisor. -/
def support (D : CartierDivisor X) : Set X := (D.trivialOpen : Set X)ᶜ

/-- Definitional unfolding of `support`. -/
theorem support_def (D : CartierDivisor X) : D.support = (D.trivialOpen : Set X)ᶜ := by rfl

/-- The support $\mathrm{Supp}(D)$ of any Cartier divisor $D$ is closed in $X$. -/
theorem isClosed_support (D : CartierDivisor X) : IsClosed D.support :=
  D.trivialOpen.isOpen.isClosed_compl

/-- A Cartier divisor $D$ restricts to $0$ on its triviality open subset $U_{\mathrm{triv}}(D)$. -/
@[simp]
theorem restrict_trivialOpen (D : CartierDivisor X) : D |_ D.trivialOpen = 0 := by
  let S : Set X.Opens := {U : X.Opens | D |_ U = 0}
  have hle : ∀ u : S, u.1 ≤ D.trivialOpen := fun u ↦ (trivialOpen_def D).symm ▸ le_sSup u.2
  refine (Scheme.cartierDivisorSheaf X).eq_of_locally_eq' (fun u : S ↦ u.1) D.trivialOpen
    (fun u ↦ homOfLE (hle u)) (by rw [trivialOpen_def, sSup_eq_iSup']) _ _ fun u ↦ ?_
  exact (TopCat.Presheaf.restrict_restrict (hle u) le_top D).trans (u.2.trans (map_zero _).symm)

/-- An open subset $U \subseteq X$ satisfies $U \subseteq U_{\mathrm{triv}}(D)$ iff $D|_U = 0$. -/
@[simp, grind =]
theorem le_trivialOpen_iff {D : CartierDivisor X} {U : X.Opens} :
    U ≤ D.trivialOpen ↔ D |_ U = 0 := by
  refine ⟨fun hU ↦ ?_, fun hU ↦ (trivialOpen_def D).symm ▸ le_sSup hU⟩
  rw [← TopCat.Presheaf.restrict_restrict hU le_top D, restrict_trivialOpen]
  simp [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict]

/-- Pointwise criterion: $x \in U_{\mathrm{triv}}(D)$ iff $1$ is a local equation of $D$ at $x$. -/
theorem mem_trivialOpen_iff {D : CartierDivisor X} {x : X} :
    x ∈ D.trivialOpen ↔ D.IsLocalEquationAt x 1 := by
  rw [trivialOpen_def, Opens.mem_sSup, isLocalEquationAt_iff]
  refine ⟨fun ⟨V, hV, hxV⟩ ↦ ?_, fun ⟨V, hxV, hV⟩ ↦ ?_⟩
  · let _ : Nonempty V := ⟨⟨x, hxV⟩⟩
    exact ⟨V, hxV, by rw [ofMul_one, map_zero, hV]⟩
  · let _ : Nonempty V := ⟨⟨x, hxV⟩⟩
    rw [ofMul_one, map_zero] at hV; exact ⟨V, hV.symm, hxV⟩

/-- Pointwise criterion: $x \in \mathrm{Supp}(D)$ iff $1$ is not a local equation of $D$ at $x$. -/
theorem mem_support_iff {D : CartierDivisor X} {x : X} :
    x ∈ D.support ↔ ¬ D.IsLocalEquationAt x 1 := by
  rw [support_def, Set.mem_compl_iff, SetLike.mem_coe, mem_trivialOpen_iff]

/-- The generic point $\eta \in X$ lies in $U_{\mathrm{triv}}(D)$ for every Cartier divisor $D$. -/
theorem genericPoint_mem_trivialOpen (D : CartierDivisor X) :
    genericPoint X ∈ D.trivialOpen := by
  obtain ⟨f, hf⟩ := D.exists_isLocalEquationAt (genericPoint X)
  obtain ⟨V, hηV, hV⟩ := isLocalEquationAt_iff.mp hf
  obtain ⟨W₁, hη₁, a, ha⟩ := X.presheaf.exists_germ_eq (f : X.presheaf.stalk (genericPoint X))
  obtain ⟨W₂, hη₂, b, hb⟩ :=
    X.presheaf.exists_germ_eq ((f⁻¹ : X.functionFieldˣ) : X.presheaf.stalk (genericPoint X))
  let W : X.Opens := V ⊓ W₁ ⊓ W₂; have hηW : genericPoint X ∈ W := ⟨⟨hηV, hη₁⟩, hη₂⟩
  let _ : Nonempty V := ⟨⟨genericPoint X, hηV⟩⟩; let _ : Nonempty W := ⟨⟨genericPoint X, hηW⟩⟩
  have hWW₁ : W ≤ W₁ := (inf_le_left : W ≤ V ⊓ W₁).trans inf_le_right
  set a' : Γ(X, W) := X.presheaf.map (homOfLE hWW₁).op a
  set b' : Γ(X, W) := X.presheaf.map (homOfLE (inf_le_right : W ≤ W₂)).op b
  have ha' : X.germToFunctionField W a' = f :=
    (X.presheaf.germ_res_apply (homOfLE hWW₁) (genericPoint X) hηW a).trans ha
  have hb' : X.germToFunctionField W b' = (f⁻¹ : X.functionFieldˣ) :=
    (X.presheaf.germ_res_apply (homOfLE inf_le_right) (genericPoint X) hηW b).trans hb
  have hab : a' * b' = 1 := X.germToFunctionField_injective W <| by
    rw [map_mul, ha', hb', Units.mul_inv, map_one]
  let u : Γ(X, W)ˣ := ⟨a', b', hab, mul_comm b' a' ▸ hab⟩
  have hDW : D |_ W = 0 := by
    rw [← rationalUnitClass_eq_of_le ((inf_le_left : W ≤ V ⊓ W₁).trans inf_le_left) hV,
      ← (Units.ext ha' : Units.map (X.germToFunctionField W).hom u = f),
      rationalUnitClass_germToFunctionField_eq_zero]
  exact le_trivialOpen_iff.mpr hDW hηW

/-- The triviality open subset $U_{\mathrm{triv}}(D)$ is dense in the integral scheme $X$. -/
theorem dense_trivialOpen (D : CartierDivisor X) : Dense (D.trivialOpen : Set X) := by
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]; intro x
  have hsub := closure_mono (Set.singleton_subset_iff.mpr (genericPoint_mem_trivialOpen D))
  rw [genericPoint_closure] at hsub; exact hsub (Set.mem_univ x)

/-- The generic point $\eta \in X$ never lies in $\mathrm{Supp}(D)$. -/
theorem genericPoint_notMem_support (D : CartierDivisor X) : genericPoint X ∉ D.support := by
  rw [support_def, Set.mem_compl_iff, SetLike.mem_coe, not_not]
  exact genericPoint_mem_trivialOpen D

/-- The zero Cartier divisor has triviality open subset $\top$. -/
@[simp]
theorem trivialOpen_zero : (0 : CartierDivisor X).trivialOpen = ⊤ := by
  rw [eq_top_iff, le_trivialOpen_iff]; simp [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict]

/-- The zero Cartier divisor has empty support. -/
@[simp]
theorem support_zero : (0 : CartierDivisor X).support = ∅ := by
  rw [support_def, trivialOpen_zero, Opens.coe_top, Set.compl_univ]

/-- The triviality open subset of a Cartier divisor $D$ is all of $X$ if and only if $D = 0$. -/
@[simp, grind =]
theorem trivialOpen_eq_top_iff {D : CartierDivisor X} : D.trivialOpen = ⊤ ↔ D = 0 := by
  rw [← top_le_iff, le_trivialOpen_iff, restrict_top_cartierDivisor]

/-- The support of a Cartier divisor $D$ is empty if and only if $D = 0$. -/
@[simp, grind =]
theorem support_eq_empty_iff {D : CartierDivisor X} : D.support = ∅ ↔ D = 0 := by
  rw [support_def, Set.compl_empty_iff, ← Opens.coe_top, SetLike.coe_set_eq, trivialOpen_eq_top_iff]

/-- Negation preserves the triviality open: $U_{\mathrm{triv}}(-D) = U_{\mathrm{triv}}(D)$. -/
@[simp]
theorem trivialOpen_neg (D : CartierDivisor X) : (-D).trivialOpen = D.trivialOpen := by
  have hle : ∀ E : CartierDivisor X, E.trivialOpen ≤ (-E).trivialOpen := fun E ↦ by
    rw [le_trivialOpen_iff]
    have hneg : (-E) |_ E.trivialOpen = -(E |_ E.trivialOpen) := by
      simp [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict]
    rw [hneg, restrict_trivialOpen, neg_zero]
  have h1 := hle (-D); rw [neg_neg] at h1; exact le_antisymm h1 (hle D)

/-- Negation preserves the closed support: $\mathrm{Supp}(-D) = \mathrm{Supp}(D)$. -/
@[simp]
theorem support_neg (D : CartierDivisor X) : (-D).support = D.support := by
  rw [support_def, trivialOpen_neg, ← support_def]

/-- Inclusion $U_{\mathrm{triv}}(D) \cap U_{\mathrm{triv}}(E) \subseteq
U_{\mathrm{triv}}(D + E)$. -/
theorem inf_trivialOpen_le_trivialOpen_add (D E : CartierDivisor X) :
    D.trivialOpen ⊓ E.trivialOpen ≤ (D + E).trivialOpen := by
  rw [le_trivialOpen_iff]
  have hadd : (D + E) |_ (D.trivialOpen ⊓ E.trivialOpen) =
      D |_ (D.trivialOpen ⊓ E.trivialOpen) + E |_ (D.trivialOpen ⊓ E.trivialOpen) := by
    simp [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict]
  rw [hadd, le_trivialOpen_iff.mp inf_le_left, le_trivialOpen_iff.mp inf_le_right, add_zero]

/-- Subadditivity of support: $\mathrm{Supp}(D + E) \subseteq \mathrm{Supp}(D) \cup
\mathrm{Supp}(E)$. -/
theorem support_add_subset (D E : CartierDivisor X) :
    (D + E).support ⊆ D.support ∪ E.support := by
  rw [support_def, support_def, support_def, ← Set.compl_inter, ← Opens.coe_inf]
  exact Set.compl_subset_compl.mpr (inf_trivialOpen_le_trivialOpen_add D E)

/-- **Support comparison for effective Cartier divisors:** for $D \ge 0$,
$\mathrm{Supp}(D) = V(\mathcal{I}_D)$. -/
theorem IsEffective.support_eq_idealSheaf_support {D : CartierDivisor X} (hD : D.IsEffective) :
    D.support = (hD.idealSheaf.support : Set X) := by
  ext x; rw [← not_iff_not, mem_support_iff, not_not, SetLike.mem_coe]
  obtain ⟨U, -, hxU, f, a, -, hfU, ha⟩ :=
    hD.exists_affineOpen_localEquation_le ⊤ (Opens.mem_top x)
  let _ : Nonempty U.1 := ⟨⟨x, hxU⟩⟩
  rw [hD.idealSheaf.mem_support_iff_of_mem hxU, hD.idealSheaf_ideal_eq_span U hfU ha,
    X.zeroLocus_span, Scheme.mem_zeroLocus_iff]
  have hbasic : (∀ s : Γ(X, U), s ∈ ({a} : Set Γ(X, U)) → x ∉ X.basicOpen s) ↔
      x ∉ X.basicOpen a := by simp
  rw [hbasic, not_not, X.mem_basicOpen a x hxU]
  constructor
  · intro h1
    obtain ⟨V, hxV, hV⟩ := isLocalEquationAt_iff.mp h1
    let _ : Nonempty V := ⟨⟨x, hxV⟩⟩
    obtain ⟨g, hgV, hxg⟩ := U.2.exists_basicOpen_le ⟨x, hxV⟩ hxU
    have hbgU : X.basicOpen g ≤ U.1 := X.basicOpen_le g
    let _ : Nonempty (X.basicOpen g) := ⟨⟨x, hxg⟩⟩
    obtain ⟨r, hr⟩ := (Scheme.rationalUnitClass_eq_rationalUnitClass_iff X (X.basicOpen g) f 1).mp
      ((rationalUnitClass_eq_of_le hbgU hfU).trans (rationalUnitClass_eq_of_le hgV hV).symm)
    rw [mul_one, Scheme.regularUnitToFunctionField_apply] at hr
    have hrval : (r : Γ(X, X.basicOpen g)) = X.presheaf.map (homOfLE hbgU).op a :=
      X.germToFunctionField_injective (X.basicOpen g) <| (congrArg Units.val hr).trans
        ((X.presheaf.germ_res_apply (homOfLE hbgU) (genericPoint X) _ a).trans ha).symm
    rw [← X.presheaf.germ_res_apply (homOfLE hbgU) x hxg a, ← hrval]
    exact r.isUnit.map (X.presheaf.germ (X.basicOpen g) x hxg).hom
  · intro hu
    have hxa : x ∈ X.basicOpen a := (X.mem_basicOpen a x hxU).mpr hu
    let _ : Nonempty (X.basicOpen a) := ⟨⟨x, hxa⟩⟩
    let r : Γ(X, X.basicOpen a)ˣ := (X.toRingedSpace.isUnit_res_basicOpen a).unit
    have hrf : Units.map (X.germToFunctionField (X.basicOpen a)).hom r = f := Units.ext <|
      (X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le a)) (genericPoint X) _ a).trans ha
    have hDba : D |_ X.basicOpen a = 0 := by
      rw [← rationalUnitClass_eq_of_le (X.basicOpen_le a) hfU, ← hrf,
        Scheme.rationalUnitClass_germToFunctionField_eq_zero]
    exact mem_trivialOpen_iff.mp (le_trivialOpen_iff.mpr hDba hxa)

/-! ### Concrete Witnesses on $\mathrm{Spec}\,\mathbb{Z}$ -/

section SpecIntWitnesses

private def specIntNatUnit (n : ℕ) (hn : (n : ℤ) ≠ 0) : (Spec (.of ℤ)).functionFieldˣ :=
  Units.mk0 ((Spec (.of ℤ)).germToFunctionField ⊤ (n : Γ(Spec (.of ℤ), ⊤))) fun h ↦ hn <| by
    have hn0 := (Spec (.of ℤ)).germToFunctionField_injective ⊤ (h.trans (map_zero _).symm)
    simpa only [map_natCast, map_zero] using congrArg (Scheme.ΓSpecIso (.of ℤ)).hom.hom hn0

/-- The rational unit $2 \in K(\mathrm{Spec}\,\mathbb{Z})^\times$. -/
def cartierUnitTwoSpecInt : (Spec (.of ℤ)).functionFieldˣ := specIntNatUnit 2 (by omega)

/-- Underlying function-field element of `cartierUnitTwoSpecInt`. -/
@[simp, grind =] lemma val_cartierUnitTwoSpecInt :
    (cartierUnitTwoSpecInt : (Spec (.of ℤ)).functionField) =
      (Spec (.of ℤ)).germToFunctionField ⊤ 2 := by rfl

/-- The rational unit $3 \in K(\mathrm{Spec}\,\mathbb{Z})^\times$. -/
def cartierUnitThreeSpecInt : (Spec (.of ℤ)).functionFieldˣ := specIntNatUnit 3 (by omega)

/-- Underlying function-field element of `cartierUnitThreeSpecInt`. -/
@[simp, grind =] lemma val_cartierUnitThreeSpecInt :
    (cartierUnitThreeSpecInt : (Spec (.of ℤ)).functionField) =
      (Spec (.of ℤ)).germToFunctionField ⊤ 3 := by rfl

/-- The principal Cartier divisor $D_2 = \mathrm{div}(2)$ on $\mathrm{Spec}\,\mathbb{Z}$. -/
def cartierDivTwoSpecInt : CartierDivisor (Spec (.of ℤ)) :=
  principalCartierDivisor (Spec (.of ℤ)) cartierUnitTwoSpecInt

/-- Definitional unfolding of `cartierDivTwoSpecInt`. -/
theorem cartierDivTwoSpecInt_def :
    cartierDivTwoSpecInt = principalCartierDivisor (Spec (.of ℤ)) cartierUnitTwoSpecInt := by rfl

/-- The principal Cartier divisor $D_3 = \mathrm{div}(3)$ on $\mathrm{Spec}\,\mathbb{Z}$. -/
def cartierDivThreeSpecInt : CartierDivisor (Spec (.of ℤ)) :=
  principalCartierDivisor (Spec (.of ℤ)) cartierUnitThreeSpecInt

/-- Definitional unfolding of `cartierDivThreeSpecInt`. -/
theorem cartierDivThreeSpecInt_def :
    cartierDivThreeSpecInt =
      principalCartierDivisor (Spec (.of ℤ)) cartierUnitThreeSpecInt := by rfl

private lemma not_principal_specInt_le (m n : ℕ) (u v : (Spec (.of ℤ)).functionFieldˣ)
    (hu : (u : (Spec (.of ℤ)).functionField) = (Spec (.of ℤ)).germToFunctionField ⊤ m)
    (hv : (v : (Spec (.of ℤ)).functionField) = (Spec (.of ℤ)).germToFunctionField ⊤ n)
    (hndvd : ¬ ((m : ℤ) ∣ (n : ℤ))) :
    ¬ (principalCartierDivisor (Spec (.of ℤ)) u ≤ principalCartierDivisor (Spec (.of ℤ)) v) := by
  rw [le_def, sub_eq_add_neg, ← principalCartierDivisor_inv, ← principalCartierDivisor_mul,
    isEffective_principalCartierDivisor_iff]
  rintro ⟨a, ha⟩
  have hmul : (Spec (.of ℤ)).germToFunctionField ⊤ ((m : Γ(Spec (.of ℤ), ⊤)) * a) =
      (Spec (.of ℤ)).germToFunctionField ⊤ (n : Γ(Spec (.of ℤ), ⊤)) := by
    rw [map_mul, ha, Units.val_mul, ← hu, ← hv, mul_left_comm, Units.mul_inv, mul_one]
  have hma := (Spec (.of ℤ)).germToFunctionField_injective ⊤ hmul
  refine hndvd ⟨(Scheme.ΓSpecIso (.of ℤ)).hom.hom a, ?_⟩
  simpa only [map_mul, map_natCast, eq_comm] using congrArg (Scheme.ΓSpecIso (.of ℤ)).hom.hom hma

/-- Strict positivity witness $0 < \mathrm{div}(2)$ on $\mathrm{Spec}\,\mathbb{Z}$. -/
theorem cartierDivTwoSpecInt_pos : 0 < cartierDivTwoSpecInt := by
  refine lt_iff_le_not_ge.mpr ⟨nonneg_iff_isEffective.mpr
    ((isEffective_principalCartierDivisor_iff _).mpr ⟨2, rfl⟩), ?_⟩
  rw [← principalCartierDivisor_one (Spec (.of ℤ)), cartierDivTwoSpecInt_def]
  exact not_principal_specInt_le 2 1 cartierUnitTwoSpecInt 1 (by simp) (by simp)
    (by rintro ⟨k, hk⟩; omega)

/-- Witness $\mathrm{div}(2) \not\le \mathrm{div}(3)$ on $\mathrm{Spec}\,\mathbb{Z}$. -/
theorem not_cartierDivTwoSpecInt_le_three : ¬ (cartierDivTwoSpecInt ≤ cartierDivThreeSpecInt) :=
  not_principal_specInt_le 2 3 _ _ (by simp) (by simp) (by rintro ⟨k, hk⟩; omega)

/-- Witness $\mathrm{div}(3) \not\le \mathrm{div}(2)$ on $\mathrm{Spec}\,\mathbb{Z}$. -/
theorem not_cartierDivThreeSpecInt_le_two : ¬ (cartierDivThreeSpecInt ≤ cartierDivTwoSpecInt) :=
  not_principal_specInt_le 3 2 _ _ (by simp) (by simp) (by rintro ⟨k, hk⟩; omega)

/-- Nonempty support witness: $\mathrm{Supp}(\mathrm{div}(2)) \ne \emptyset$. -/
theorem support_cartierDivTwoSpecInt_nonempty : cartierDivTwoSpecInt.support.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr (support_eq_empty_iff.not.mpr cartierDivTwoSpecInt_pos.ne')

/-- Proper support witness: $\mathrm{Supp}(\mathrm{div}(2)) \ne \mathrm{Spec}\,\mathbb{Z}$. -/
theorem support_cartierDivTwoSpecInt_ne_univ : cartierDivTwoSpecInt.support ≠ Set.univ :=
  fun h ↦ genericPoint_notMem_support cartierDivTwoSpecInt (h ▸ Set.mem_univ _)

/-- The monoid of effective Cartier divisors on $\mathrm{Spec}\,\mathbb{Z}$ is nontrivial. -/
scoped instance instNontrivialEffectiveSubmonoidSpecInt :
    Nontrivial (effectiveSubmonoid (Spec (.of ℤ))) :=
  ⟨⟨⟨cartierDivTwoSpecInt,
      (mem_effectiveSubmonoid _).mpr (nonneg_iff_isEffective.mp cartierDivTwoSpecInt_pos.le)⟩, 0,
    fun h ↦ cartierDivTwoSpecInt_pos.ne' (congrArg Subtype.val h)⟩⟩

/-- The monoid of effective Cartier ideal sheaves on $\mathrm{Spec}\,\mathbb{Z}$ is nontrivial. -/
scoped instance instNontrivialEffectiveCartierSubmonoidSpecInt :
    Nontrivial (effectiveCartierSubmonoid (Spec (.of ℤ))) :=
  (effectiveCartierSubmonoidAddEquiv (Spec (.of ℤ))).symm.injective.nontrivial

/-- Negative membership witness: $\bot \notin \mathrm{CaDiv}^+(\mathrm{Spec}\,\mathbb{Z})$. -/
theorem bot_notMem_effectiveCartierSubmonoid_specInt :
    (⊥ : (Spec (.of ℤ)).IdealSheafData) ∉ effectiveCartierSubmonoid (Spec (.of ℤ)) := by
  rw [mem_effectiveCartierSubmonoid_iff, isEffectiveCartier_iff]; intro h
  obtain ⟨U, hxU, a, haReg, hUa⟩ := h (genericPoint (Spec (.of ℤ)))
  let _ : Nonempty U.1 := ⟨⟨genericPoint (Spec (.of ℤ)), hxU⟩⟩
  rw [Scheme.IdealSheafData.ideal_bot, Pi.bot_apply, eq_comm, Ideal.span_singleton_eq_bot] at hUa
  exact one_ne_zero (haReg (by change a • (1 : Γ(Spec (.of ℤ), U)) = a • 0; simp [hUa]))

end SpecIntWitnesses

end

end TauCeti.AlgebraicGeometry.Scheme.CartierDivisor
