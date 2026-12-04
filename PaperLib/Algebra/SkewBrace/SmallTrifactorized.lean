module

public import PaperLib.Algebra.SkewBrace.Holomorph
public import PaperLib.GroupTheory.Holomorph.ConjugationAction

/-!
# The Small Trifactorized Group of a Skew Left Brace and its Automorphism Projection

This module formalizes the Ballester-Bolinches--Esteban-Romero small trifactorized group
$\mathsf{S}(B) = (S_B, K_0, H_B, E_B) \le \mathrm{Hol}(B, +)$ associated with a skew left brace
$(B, +, \cdot)$ and its conjugation projection to $\mathrm{Aut}(B, +)$, building on
`SkewLeftBrace.toHolomorphHom`, `SkewLeftBrace.regularSubgroup`, `SkewLeftBrace.SemidirectGroup`,
and `Holomorph.conjMulAut`.

## Main declarations

* `SkewLeftBrace.rightHom_comp_toHolomorphHom`, `SkewLeftBrace.conjMulAut_toHolomorphHom`:
  automorphism-coordinate and conjugation projections of `toHolomorphHom`.
* `SkewLeftBrace.smallTrifactorizedHom`, `SkewLeftBrace.smallTrifactorizedHom_def`,
  `SkewLeftBrace.left_smallTrifactorizedHom`, `SkewLeftBrace.right_smallTrifactorizedHom`,
  `SkewLeftBrace.smallTrifactorizedHom_diagHom`: canonical homomorphism
  `SemidirectGroup A →* Holomorph (Multiplicative A)`.
* `SkewLeftBrace.holomorphAutSubgroup`, `SkewLeftBrace.holomorphAutSubgroup_def`,
  `SkewLeftBrace.mem_holomorphAutSubgroup_iff`: the $\lambda$-automorphism stabilizer subgroup
  $E_A = \{(0, \lambda_b) \mid b \in A\} \le \mathrm{Hol}(A, +)$.
* `SkewLeftBrace.smallTrifactorizedSubgroup`, `SkewLeftBrace.smallTrifactorizedSubgroup_def`,
  `SkewLeftBrace.map_smallTrifactorizedHom_kerSubgroup`,
  `SkewLeftBrace.map_smallTrifactorizedHom_diagSubgroup`,
  `SkewLeftBrace.map_smallTrifactorizedHom_compSubgroup`,
  `SkewLeftBrace.range_smallTrifactorizedHom`: the small trifactorized subgroup
  $S_A = K_0 H_A \le \mathrm{Hol}(A, +)$ and its images from `SemidirectGroup A`.
* `SkewLeftBrace.isLocalFactorization_translation_regularSubgroup`,
  `SkewLeftBrace.isLocalFactorization_translation_holomorphAut`,
  `SkewLeftBrace.isLocalFactorization_regularSubgroup_holomorphAut`,
  `SkewLeftBrace.disjoint_translation_holomorphAut`,
  `SkewLeftBrace.disjoint_regularSubgroup_holomorphAut`,
  `SkewLeftBrace.disjoint_centralizer_translation_holomorphAut`: the triple local factorization
  $S_A = K_0 H_A = K_0 E_A = H_A E_A$ and pairwise/centralizer disjointness relations.
* `SkewLeftBrace.map_conjMulAut_holomorphAutSubgroup`,
  `SkewLeftBrace.map_rightHom_regularSubgroup`,
  `SkewLeftBrace.isLocalFactorization_conjMulAut_regular_lambda`,
  `SkewLeftBrace.isLocalFactorization_conjMulAut_regular_innerAut`,
  `SkewLeftBrace.isLocalFactorization_lambda_innerAut`: projected factorizations in
  $\mathrm{Aut}(A, +)$ linking $\alpha(H_A)$, $\mathrm{Im}(\lambda)$, and $\mathrm{Inn}(A, +)$.
* `SkewLeftBrace.zmod4LeftBrace_smallTrifactorized_witness`: domain-authentic nontrivial witness on
  `ZMod4LeftBrace`.
-/

public section

open scoped Pointwise

private theorem isLocalFactorization_map {G G' : Type*} [Group G] [Group G']
    {A B H : Subgroup G} (h : A.IsLocalFactorization B H) (f : G →* G') :
    (A.map f).IsLocalFactorization (B.map f) (H.map f) := by
  refine ⟨Subgroup.map_mono h.left_le, Subgroup.map_mono h.right_le, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    dsimp only
    rw [← map_mul]
    exact ⟨a * b, h.mul_eq_coe ▸ Set.mul_mem_mul ha hb, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := h.exists_mul_eq hx
    exact ⟨f a, ⟨a, ha, rfl⟩, f b, ⟨b, hb, rfl⟩, (map_mul f a b).symm⟩

namespace SkewLeftBrace

section SmallTrifactorized

variable (A : Type*) [SkewLeftBrace A]

/-- Composing `toHolomorphHom A` with `SemidirectProduct.rightHom` recovers `lambdaMulAut A`. -/
@[simp, grind =]
theorem rightHom_comp_toHolomorphHom :
    (SemidirectProduct.rightHom :
      Holomorph (Multiplicative A) →* MulAut (Multiplicative A)).comp (toHolomorphHom A) =
        lambdaMulAut A := by
  rfl

/-- Conjugation action of `toHolomorphHom A a` on `Multiplicative A`. -/
@[grind =]
theorem conjMulAut_toHolomorphHom (a : A) :
    Holomorph.conjMulAut (Multiplicative A) (toHolomorphHom A a) =
      MulAut.conj (Multiplicative.ofAdd a) * lambdaMulAut A a := by
  rw [Holomorph.conjMulAut_apply, toHolomorphHom_left, toHolomorphHom_right]

/-- Canonical homomorphism from the associated semidirect product `SemidirectGroup A` to
`Holomorph (Multiplicative A)` sending `(x, b) ↦ (x, lambdaMulAut A b)`. -/
def smallTrifactorizedHom : SemidirectGroup A →* Holomorph (Multiplicative A) :=
  SemidirectProduct.map (MonoidHom.id (Multiplicative A)) (lambdaMulAut A) fun _ ↦ rfl

/-- Definitional expansion of `SkewLeftBrace.smallTrifactorizedHom`. -/
theorem smallTrifactorizedHom_def (z : SemidirectGroup A) :
    smallTrifactorizedHom A z = ⟨z.left, lambdaMulAut A z.right⟩ := by
  rfl

@[simp, grind =]
theorem left_smallTrifactorizedHom (z : SemidirectGroup A) :
    (smallTrifactorizedHom A z).left = z.left := by
  rfl

@[simp, grind =]
theorem right_smallTrifactorizedHom (z : SemidirectGroup A) :
    (smallTrifactorizedHom A z).right = lambdaMulAut A z.right := by
  rfl

@[simp, grind =]
theorem smallTrifactorizedHom_diagHom (a : A) :
    smallTrifactorizedHom A (SemidirectGroup.diagHom A a) = toHolomorphHom A a := by
  apply SemidirectProduct.ext <;> rfl

/-- The $\lambda$-automorphism stabilizer subgroup
$E = \{(0, \lambda_b) \mid b \in A\} \le \mathrm{Hol}(A, +)$. -/
def holomorphAutSubgroup : Subgroup (Holomorph (Multiplicative A)) :=
  ((lambdaMulAut A).range).map SemidirectProduct.inr

/-- Definitional expansion of `SkewLeftBrace.holomorphAutSubgroup`. -/
theorem holomorphAutSubgroup_def :
    holomorphAutSubgroup A = ((lambdaMulAut A).range).map SemidirectProduct.inr := by
  rfl

variable {A} in
@[simp, grind =]
theorem mem_holomorphAutSubgroup_iff
    {x : Holomorph (Multiplicative A)} :
    x ∈ holomorphAutSubgroup A ↔ x.left = 1 ∧ x.right ∈ (lambdaMulAut A).range := by
  simp only [holomorphAutSubgroup_def, Subgroup.mem_map, MonoidHom.mem_range]
  constructor
  · rintro ⟨α, ⟨b, rfl⟩, rfl⟩
    exact ⟨rfl, b, rfl⟩
  · rintro ⟨hl, b, hr⟩
    exact ⟨lambdaMulAut A b, ⟨b, rfl⟩, SemidirectProduct.ext hl.symm hr⟩

/-- The **small trifactorized group** $S = K_0 H \le \mathrm{Hol}(A, +)$ associated with a skew
left brace $A$. -/
def smallTrifactorizedSubgroup : Subgroup (Holomorph (Multiplicative A)) :=
  Holomorph.translationSubgroup (Multiplicative A) ⊔ regularSubgroup A

/-- Definitional expansion of `SkewLeftBrace.smallTrifactorizedSubgroup`. -/
theorem smallTrifactorizedSubgroup_def :
    smallTrifactorizedSubgroup A =
      Holomorph.translationSubgroup (Multiplicative A) ⊔ regularSubgroup A := by
  rfl

/-- Mapping `kerSubgroup A` along `smallTrifactorizedHom A` yields
`Holomorph.translationSubgroup (Multiplicative A)`. -/
theorem map_smallTrifactorizedHom_kerSubgroup :
    (SemidirectGroup.kerSubgroup A).map (smallTrifactorizedHom A) =
      Holomorph.translationSubgroup (Multiplicative A) := by
  ext z
  simp only [Subgroup.mem_map, SemidirectGroup.mem_kerSubgroup_iff,
    Holomorph.mem_translationSubgroup_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [right_smallTrifactorizedHom, hy, map_one]
  · intro hz
    refine ⟨⟨z.left, 1⟩, rfl, SemidirectProduct.ext rfl ?_⟩
    rw [right_smallTrifactorizedHom, map_one, hz]

/-- Mapping `diagSubgroup A` along `smallTrifactorizedHom A` yields `regularSubgroup A`. -/
theorem map_smallTrifactorizedHom_diagSubgroup :
    (SemidirectGroup.diagSubgroup A).map (smallTrifactorizedHom A) = regularSubgroup A := by
  ext z
  simp only [Subgroup.mem_map, SemidirectGroup.diagSubgroup_def, MonoidHom.mem_range,
    regularSubgroup_def]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, (smallTrifactorizedHom_diagHom A a).symm⟩
  · rintro ⟨a, rfl⟩
    exact ⟨SemidirectGroup.diagHom A a, ⟨a, rfl⟩, smallTrifactorizedHom_diagHom A a⟩

/-- Mapping `compSubgroup A` along `smallTrifactorizedHom A` yields `holomorphAutSubgroup A`. -/
theorem map_smallTrifactorizedHom_compSubgroup :
    (SemidirectGroup.compSubgroup A).map (smallTrifactorizedHom A) = holomorphAutSubgroup A := by
  ext z
  simp only [Subgroup.mem_map, SemidirectGroup.compSubgroup_def, MonoidHom.mem_range,
    holomorphAutSubgroup_def]
  constructor
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨lambdaMulAut A b, ⟨b, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
    exact ⟨SemidirectGroup.inr A b, ⟨b, rfl⟩, rfl⟩

/-- The image of `smallTrifactorizedHom A` is precisely `smallTrifactorizedSubgroup A`. -/
theorem range_smallTrifactorizedHom :
    (smallTrifactorizedHom A).range = smallTrifactorizedSubgroup A := by
  rw [← Subgroup.map_top, ← (SemidirectGroup.isFactorization_kerSubgroup_diagSubgroup A).sup_eq_top,
    Subgroup.map_sup, map_smallTrifactorizedHom_kerSubgroup, map_smallTrifactorizedHom_diagSubgroup,
    smallTrifactorizedSubgroup_def]

/-- Trifactorization component $S = K_0 H$. -/
theorem isLocalFactorization_translation_regularSubgroup :
    (Holomorph.translationSubgroup (Multiplicative A)).IsLocalFactorization
      (regularSubgroup A) (smallTrifactorizedSubgroup A) := by
  rw [← range_smallTrifactorizedHom, ← map_smallTrifactorizedHom_kerSubgroup,
    ← map_smallTrifactorizedHom_diagSubgroup, ← Subgroup.map_top (smallTrifactorizedHom A)]
  exact isLocalFactorization_map
    ((Subgroup.isLocalFactorization_top_iff).mpr
      (SemidirectGroup.isFactorization_kerSubgroup_diagSubgroup A))
    (smallTrifactorizedHom A)

/-- Trifactorization component $S = K_0 E$. -/
theorem isLocalFactorization_translation_holomorphAut :
    (Holomorph.translationSubgroup (Multiplicative A)).IsLocalFactorization
      (holomorphAutSubgroup A) (smallTrifactorizedSubgroup A) := by
  rw [← range_smallTrifactorizedHom, ← map_smallTrifactorizedHom_kerSubgroup,
    ← map_smallTrifactorizedHom_compSubgroup, ← Subgroup.map_top (smallTrifactorizedHom A)]
  exact isLocalFactorization_map
    ((Subgroup.isLocalFactorization_top_iff).mpr
      (SemidirectGroup.isFactorization_kerSubgroup_compSubgroup A))
    (smallTrifactorizedHom A)

/-- Trifactorization component $S = H E$. -/
theorem isLocalFactorization_regularSubgroup_holomorphAut :
    (regularSubgroup A).IsLocalFactorization
      (holomorphAutSubgroup A) (smallTrifactorizedSubgroup A) := by
  rw [← range_smallTrifactorizedHom, ← map_smallTrifactorizedHom_diagSubgroup,
    ← map_smallTrifactorizedHom_compSubgroup, ← Subgroup.map_top (smallTrifactorizedHom A)]
  exact isLocalFactorization_map
    ((Subgroup.isLocalFactorization_top_iff).mpr
      (SemidirectGroup.isFactorization_diagSubgroup_compSubgroup A))
    (smallTrifactorizedHom A)

/-- Pairwise trivial intersection $K_0 \cap E = \{1\}$ in the small trifactorized group. -/
theorem disjoint_translation_holomorphAut :
    Disjoint (Holomorph.translationSubgroup (Multiplicative A)) (holomorphAutSubgroup A) := by
  refine (Holomorph.isComplement'_translationSubgroup_autSubgroup.disjoint).mono_right ?_
  rintro x hx
  exact (Holomorph.mem_autSubgroup_iff x).mpr (mem_holomorphAutSubgroup_iff.mp hx).1

/-- Pairwise trivial intersection $H \cap E = \{1\}$ in the small trifactorized group. -/
theorem disjoint_regularSubgroup_holomorphAut :
    Disjoint (regularSubgroup A) (holomorphAutSubgroup A) := by
  have hdisj : Disjoint (regularSubgroup A) (Holomorph.autSubgroup (Multiplicative A)) :=
    (Holomorph.injective_projLeft_restrict_iff (regularSubgroup A)).mp
      ((Holomorph.isRegularSubgroup_iff_bijective_projLeft _).mp
        (isRegularSubgroup_regularSubgroup (B := A))).injective
      |> disjoint_iff.mpr
  refine hdisj.mono_right ?_
  rintro x hx
  exact (Holomorph.mem_autSubgroup_iff x).mpr (mem_holomorphAutSubgroup_iff.mp hx).1

/-- Centralizer intersection $C_{\mathrm{Hol}(A, +)}(K_0) \cap E = \{1\}$. -/
theorem disjoint_centralizer_translation_holomorphAut :
    Disjoint
      (Subgroup.centralizer (Holomorph.translationSubgroup (Multiplicative A) :
        Set (Holomorph (Multiplicative A))))
      (holomorphAutSubgroup A) := by
  rw [← Holomorph.ker_conjMulAut, Subgroup.disjoint_def]
  intro x hxK hxE
  rcases mem_holomorphAutSubgroup_iff.mp hxE with ⟨hl, _⟩
  have hr : x.right = 1 := by
    have hconj : Holomorph.conjMulAut (Multiplicative A) x = 1 := hxK
    rw [Holomorph.conjMulAut_apply, hl, map_one, one_mul] at hconj
    exact hconj
  exact SemidirectProduct.ext hl hr

/-- Conjugation projection of $E$ equals `(lambdaMulAut A).range ≤ MulAut (Multiplicative A)`. -/
theorem map_conjMulAut_holomorphAutSubgroup :
    (holomorphAutSubgroup A).map (Holomorph.conjMulAut (Multiplicative A)) =
      (lambdaMulAut A).range := by
  ext α
  simp only [Subgroup.mem_map, mem_holomorphAutSubgroup_iff, MonoidHom.mem_range]
  constructor
  · rintro ⟨x, ⟨hl, b, hrb⟩, rfl⟩
    refine ⟨b, ?_⟩
    rw [Holomorph.conjMulAut_apply, hl, map_one, one_mul, hrb]
  · rintro ⟨b, rfl⟩
    exact ⟨SemidirectProduct.inr (lambdaMulAut A b), ⟨rfl, b, rfl⟩, Holomorph.conjMulAut_inr _⟩

/-- Mapping `regularSubgroup A` under `SemidirectProduct.rightHom` equals
`(lambdaMulAut A).range`. -/
theorem map_rightHom_regularSubgroup :
    (regularSubgroup A).map SemidirectProduct.rightHom = (lambdaMulAut A).range := by
  ext α
  simp only [Subgroup.mem_map, regularSubgroup_def, MonoidHom.mem_range]
  exact ⟨fun ⟨_, ⟨a, rfl⟩, ha⟩ ↦ ⟨a, by simpa [toHolomorphHom_right] using ha⟩,
    fun ⟨a, ha⟩ ↦ ⟨toHolomorphHom A a, ⟨a, rfl⟩, by simpa [toHolomorphHom_right] using ha⟩⟩

/-- Projected trifactorization $P = X Y$ in `MulAut (Multiplicative A)`, where
$X = \alpha(H)$, $Y = \mathrm{Im}(\lambda)$, and $P = \alpha(S)$. -/
theorem isLocalFactorization_conjMulAut_regular_lambda :
    ((regularSubgroup A).map (Holomorph.conjMulAut (Multiplicative A))).IsLocalFactorization
      (lambdaMulAut A).range
      ((smallTrifactorizedSubgroup A).map (Holomorph.conjMulAut (Multiplicative A))) := by
  rw [← map_conjMulAut_holomorphAutSubgroup]
  exact isLocalFactorization_map (isLocalFactorization_regularSubgroup_holomorphAut A) _

/-- Projected trifactorization $P = X \mathrm{Inn}(A, +)$ in `MulAut (Multiplicative A)`. -/
theorem isLocalFactorization_conjMulAut_regular_innerAut :
    ((regularSubgroup A).map (Holomorph.conjMulAut (Multiplicative A))).IsLocalFactorization
      (MulAut.innerAut (Multiplicative A))
      ((smallTrifactorizedSubgroup A).map (Holomorph.conjMulAut (Multiplicative A))) := by
  rw [← Holomorph.map_conjMulAut_translationSubgroup]
  exact isLocalFactorization_map (isLocalFactorization_translation_regularSubgroup A).symm _

/-- Projected trifactorization $P = Y \mathrm{Inn}(A, +)$ in `MulAut (Multiplicative A)`. -/
theorem isLocalFactorization_lambda_innerAut :
    (lambdaMulAut A).range.IsLocalFactorization
      (MulAut.innerAut (Multiplicative A))
      ((smallTrifactorizedSubgroup A).map (Holomorph.conjMulAut (Multiplicative A))) := by
  rw [← map_conjMulAut_holomorphAutSubgroup, ← Holomorph.map_conjMulAut_translationSubgroup]
  exact isLocalFactorization_map (isLocalFactorization_translation_holomorphAut A).symm _

end SmallTrifactorized

section Witness

/-- Domain-authentic nontrivial witness on `ZMod4LeftBrace`: its small trifactorized group
strictly contains `Holomorph.translationSubgroup (Multiplicative ZMod4LeftBrace)`, satisfies the
trifactorization relations, and projects to a nontrivial `lambdaMulAut` range. -/
theorem zmod4LeftBrace_smallTrifactorized_witness :
    Nontrivial ZMod4LeftBrace ∧
      smallTrifactorizedSubgroup ZMod4LeftBrace ≠
        Holomorph.translationSubgroup (Multiplicative ZMod4LeftBrace) ∧
      (holomorphAutSubgroup ZMod4LeftBrace).map
          (Holomorph.conjMulAut (Multiplicative ZMod4LeftBrace)) ≠ ⊥ := by
  refine ⟨inferInstance, ?_, ?_⟩
  · intro heq
    have hmem : toHolomorphHom ZMod4LeftBrace (ZMod4LeftBrace.mk 1) ∈
        Holomorph.translationSubgroup (Multiplicative ZMod4LeftBrace) := by
      rw [← heq, smallTrifactorizedSubgroup_def]
      exact Subgroup.mem_sup_right ⟨ZMod4LeftBrace.mk 1, rfl⟩
    rw [Holomorph.mem_translationSubgroup_iff, toHolomorphHom_right] at hmem
    have hval := congrArg (fun α : MulAut (Multiplicative ZMod4LeftBrace) ↦
      (α (Multiplicative.ofAdd (ZMod4LeftBrace.mk 1))).toAdd.val) hmem
    have h1 : (lambdaMulAut ZMod4LeftBrace (ZMod4LeftBrace.mk 1)
        (Multiplicative.ofAdd (ZMod4LeftBrace.mk 1))).toAdd.val = (3 : ZMod 4) := by
      change (lambdaFun (ZMod4LeftBrace.mk 1) (ZMod4LeftBrace.mk 1)).val = (3 : ZMod 4)
      rw [lambdaFun_apply, ZMod4LeftBrace.val_add, ZMod4LeftBrace.val_neg, ZMod4LeftBrace.val_mul]
      decide
    rw [h1] at hval
    revert hval
    decide
  · intro hbot
    have hmem : lambdaMulAut ZMod4LeftBrace (ZMod4LeftBrace.mk 1) ∈
        (⊥ : Subgroup (MulAut (Multiplicative ZMod4LeftBrace))) := by
      rw [← hbot, map_conjMulAut_holomorphAutSubgroup]
      exact ⟨ZMod4LeftBrace.mk 1, rfl⟩
    rw [Subgroup.mem_bot] at hmem
    have hval := congrArg (fun α : MulAut (Multiplicative ZMod4LeftBrace) ↦
      (α (Multiplicative.ofAdd (ZMod4LeftBrace.mk 1))).toAdd.val) hmem
    have h1 : (lambdaMulAut ZMod4LeftBrace (ZMod4LeftBrace.mk 1)
        (Multiplicative.ofAdd (ZMod4LeftBrace.mk 1))).toAdd.val = (3 : ZMod 4) := by
      change (lambdaFun (ZMod4LeftBrace.mk 1) (ZMod4LeftBrace.mk 1)).val = (3 : ZMod 4)
      rw [lambdaFun_apply, ZMod4LeftBrace.val_add, ZMod4LeftBrace.val_neg, ZMod4LeftBrace.val_mul]
      decide
    rw [h1] at hval
    revert hval
    decide

end Witness

end SkewLeftBrace
