module

public import PaperLib.Algebra.SkewBrace.Subbrace

/-!
# Rota–Baxter Operators on Groups, Exact Factorizations, and Associated Skew Left Braces

This module formalizes Rota–Baxter operators (of weight $1$) on arbitrary multiplicative and
additive groups following Guo–Lang–Sheng and Bardakov–Gubarev, the classification of idempotent
Rota–Baxter group endomorphisms via abelian-quotient kernels and coset transversals following
Childs and Catino–Mazzotta–Stefanelli, and the Bardakov–Gubarev functor associating a skew left
brace to every Rota–Baxter operator on a group together with its two-group-normality ideal
criterion.

## Main declarations

- `Group.IsRotaBaxterOp`, `AddGroup.IsRotaBaxterOp`, `Group.IsRotaBaxterOp.rangeSubgroup`,
  `AddGroup.IsRotaBaxterOp.rangeAddSubgroup`: Rota–Baxter operators and their image subgroups.
- `Group.rotaBaxterOp`, `AddGroup.rotaBaxterOp`, `Group.AreRotaBaxterEquiv`,
  `AddGroup.AreRotaBaxterEquiv`: opposite involution and isomorphism equivalence of operators.
- `AddSubgroup.IsComplement.equiv`, `Subgroup.IsComplement'.rotaBaxterOp`,
  `AddSubgroup.IsComplement'.rotaBaxterOp`: exact factorization Rota–Baxter operators.
- `MonoidHom.IsAbelianHom`, `AddMonoidHom.IsAbelianHom`, `Group.IsRotaBaxterEnd`,
  `AddGroup.IsRotaBaxterEnd`, `Subgroup.IsCosetTransversal`, `AddSubgroup.IsCosetTransversal`,
  `Subgroup.IsCosetTransversal.isRotaBaxterOp_of_quotient_mul_comm`,
  `MonoidHom.idempotent_isRotaBaxterOp_classification`: abelian homomorphisms, coset transversals,
  and classification of idempotent Rota–Baxter group endomorphisms.
- `AddGroup.RotaBaxterOp`, `AddGroup.RotaBaxterOp.SkewBrace`,
  `AddGroup.RotaBaxterOp.SkewBrace.instSkewLeftBrace`, `AddGroup.RotaBaxterOp.toMulHom`,
  `AddGroup.RotaBaxterOp.isRotaBaxterOp_skewBrace`,
  `AddGroup.RotaBaxterOp.skewBraceEquivOfAddEquiv`,
  `AddGroup.AreRotaBaxterEquiv.skewBraceEquiv`,
  `AddGroup.RotaBaxterOp.SkewBrace.isIdeal_subbrace_iff`,
  `AddGroup.RotaBaxterOp.SkewBrace.exists_ideal_coe_eq_iff`: the Bardakov–Gubarev skew left brace,
  induced morphisms, equivalence invariance, and automatic $\lambda$-invariance ideal criterion.
- `Group.isRotaBaxterOp_inv_perm_fin3`, `Group.not_isRotaBaxterOp_id_perm_fin3`,
  `Group.exists_nontrivial_isRotaBaxterOp`, `Group.exists_nontrivial_not_isRotaBaxterOp`,
  `AddGroup.RotaBaxterOp.exists_nontrivial_skewBrace_not_isTrivial`: nontrivial witnesses on $S_3$.
-/

@[expose] public section

open scoped Pointwise
open PaperLib

/-! ### 1. Rota–Baxter Operators on Multiplicative and Additive Groups -/

section RotaBaxterOperators

/-- A map $B : G \to G$ on a group $G$ is a **Rota–Baxter operator** (of weight $1$) if
$B(g) \cdot B(h) = B(g \cdot B(g) \cdot h \cdot B(g)^{-1})$ for all $g, h \in G$. -/
@[to_additive /-- A map $B : G \to G$ on an additive group $G$ is a **Rota–Baxter operator** if
$B(g) + B(h) = B(g + B(g) + h + (-B(g)))$ for all $g, h \in G$. -/]
def Group.IsRotaBaxterOp {G : Type*} [Group G] (B : G → G) : Prop :=
  ∀ g h : G, B g * B h = B (g * B g * h * (B g)⁻¹)

section BasicAPI

variable {G : Type*} [Group G]

@[to_additive] theorem Group.isRotaBaxterOp_def (B : G → G) :
    Group.IsRotaBaxterOp B = ∀ g h : G, B g * B h = B (g * B g * h * (B g)⁻¹) := rfl

@[to_additive (attr := simp, grind =)] theorem Group.isRotaBaxterOp_iff {B : G → G} :
    Group.IsRotaBaxterOp B ↔ ∀ g h : G, B g * B h = B (g * B g * h * (B g)⁻¹) := Iff.rfl

/-- Subtraction-form characterization $B(g) + B(h) = B(g + B(g) + h - B(g))$. -/
theorem AddGroup.isRotaBaxterOp_iff_sub {A : Type*} [AddGroup A] {B : A → A} :
    AddGroup.IsRotaBaxterOp B ↔ ∀ g h : A, B g + B h = B (g + B g + h - B g) := by
  simp only [AddGroup.isRotaBaxterOp_iff, sub_eq_add_neg]

/-- Pointwise Rota–Baxter identity for `B : G → G`. -/
@[to_additive] theorem Group.IsRotaBaxterOp.mul_apply_eq {B : G → G}
    (hB : Group.IsRotaBaxterOp B) (g h : G) : B g * B h = B (g * B g * h * (B g)⁻¹) := hB g h

/-- Pointwise subtraction-form Rota–Baxter identity on an additive group. -/
theorem AddGroup.IsRotaBaxterOp.add_apply_eq_sub {A : Type*} [AddGroup A] {B : A → A}
    (hB : AddGroup.IsRotaBaxterOp B) (g h : A) :
    B g + B h = B (g + B g + h - B g) := by rw [sub_eq_add_neg]; exact hB g h

/-- Every Rota–Baxter operator on a group preserves the identity element: $B(1) = 1$. -/
@[to_additive] theorem Group.IsRotaBaxterOp.map_one {B : G → G} (hB : Group.IsRotaBaxterOp B) :
    B 1 = 1 := by
  have h1 := hB 1 1; rw [one_mul, mul_one, mul_inv_cancel] at h1
  exact mul_left_cancel (h1.trans (mul_one (B 1)).symm)

/-- Inverse formula $(B(g))^{-1} = B((B(g))^{-1} \cdot g^{-1} \cdot B(g))$ for a Rota–Baxter
operator on a group. -/
@[to_additive] theorem Group.IsRotaBaxterOp.inv_apply_eq {B : G → G}
    (hB : Group.IsRotaBaxterOp B) (g : G) : (B g)⁻¹ = B ((B g)⁻¹ * g⁻¹ * B g) := by
  have h1 := hB g ((B g)⁻¹ * g⁻¹ * B g)
  have hcancel : g * B g * ((B g)⁻¹ * g⁻¹ * B g) * (B g)⁻¹ = 1 := by
    calc
      g * B g * ((B g)⁻¹ * g⁻¹ * B g) * (B g)⁻¹
          = g * (B g * ((B g)⁻¹ * (g⁻¹ * B g))) * (B g)⁻¹ := by simp only [mul_assoc]
      _ = g * (g⁻¹ * B g) * (B g)⁻¹ := by rw [mul_inv_cancel_left]
      _ = B g * (B g)⁻¹ := by rw [← mul_assoc, mul_inv_cancel, one_mul]
      _ = 1 := mul_inv_cancel (B g)
  rw [hcancel, hB.map_one] at h1
  exact inv_eq_of_mul_eq_one_right h1

/-- Subtraction-form negation formula $-B(g) = B(-B(g) - g + B(g))$ on an additive group. -/
theorem AddGroup.IsRotaBaxterOp.neg_apply_eq_sub {A : Type*} [AddGroup A] {B : A → A}
    (hB : AddGroup.IsRotaBaxterOp B) (g : A) :
    -B g = B (-B g - g + B g) := by rw [sub_eq_add_neg]; exact hB.neg_apply_eq g

/-- For any Rota–Baxter operator $B$ on $G$, its image `Set.range B` forms a subgroup of $G$. -/
@[to_additive /-- For any Rota–Baxter operator $B$ on an additive group $G$, `Set.range B` forms an
additive subgroup of $G$. -/]
def Group.IsRotaBaxterOp.rangeSubgroup {B : G → G} (hB : Group.IsRotaBaxterOp B) : Subgroup G where
  carrier := Set.range B
  one_mem' := ⟨1, hB.map_one⟩
  mul_mem' := by rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩; exact ⟨g * B g * h * (B g)⁻¹, (hB g h).symm⟩
  inv_mem' := by rintro _ ⟨g, rfl⟩; exact ⟨(B g)⁻¹ * g⁻¹ * B g, (hB.inv_apply_eq g).symm⟩

@[to_additive (attr := simp, grind =)]
theorem Group.IsRotaBaxterOp.coe_rangeSubgroup {B : G → G} (hB : Group.IsRotaBaxterOp B) :
    (hB.rangeSubgroup : Set G) = Set.range B := rfl

@[to_additive (attr := simp, grind =)]
theorem Group.IsRotaBaxterOp.mem_rangeSubgroup {B : G → G} (hB : Group.IsRotaBaxterOp B) {x : G} :
    x ∈ hB.rangeSubgroup ↔ x ∈ Set.range B := Iff.rfl

/-- Every value $B(g)$ belongs to `hB.rangeSubgroup`. -/
@[to_additive] theorem Group.IsRotaBaxterOp.apply_mem_rangeSubgroup {B : G → G}
    (hB : Group.IsRotaBaxterOp B) (g : G) : B g ∈ hB.rangeSubgroup := ⟨g, rfl⟩

/-- The constant identity map $g \mapsto 1$ is a Rota–Baxter operator on any group $G$. -/
@[to_additive] theorem Group.isRotaBaxterOp_const_one :
    Group.IsRotaBaxterOp (fun _ : G ↦ (1 : G)) := fun _ _ ↦ mul_one 1

/-- Group inversion $g \mapsto g^{-1}$ is a Rota–Baxter operator on any group $G$. -/
@[to_additive] theorem Group.isRotaBaxterOp_inv : Group.IsRotaBaxterOp (Inv.inv : G → G) :=
  fun g h ↦ by rw [mul_inv_cancel, one_mul, inv_inv, mul_inv_rev]

/-- The identity map $\mathrm{id}_G$ is a Rota–Baxter operator on $G$ iff $G$ is commutative. -/
@[to_additive] theorem Group.isRotaBaxterOp_id_iff :
    Group.IsRotaBaxterOp (id : G → G) ↔ ∀ g h : G, g * h = h * g := by
  rw [Group.isRotaBaxterOp_iff]
  refine ⟨fun h g x ↦ ?_, fun h g x ↦ ?_⟩
  · have hgx : g * x = g * (g * x * g⁻¹) := by simpa only [id_eq, mul_assoc] using h g x
    exact eq_mul_of_mul_inv_eq (mul_left_cancel hgx).symm
  · dsimp only [id_eq]; rw [mul_assoc g g x, h g x, ← mul_assoc g x g, mul_inv_cancel_right, h x g]

/-- The **opposite** operator $B^{\mathrm{op}}(g) = g^{-1} \cdot B(g^{-1})$ of $B : G \to G$. -/
@[to_additive /-- The **opposite** operator $B^{\mathrm{op}}(g) = -g + B(-g)$ of $B : G \to G$. -/]
def Group.rotaBaxterOp (B : G → G) (g : G) : G := g⁻¹ * B g⁻¹

@[to_additive] theorem Group.rotaBaxterOp_def (B : G → G) :
    Group.rotaBaxterOp B = fun g ↦ g⁻¹ * B g⁻¹ := rfl

@[to_additive (attr := simp, grind =)] theorem Group.rotaBaxterOp_apply (B : G → G) (g : G) :
    Group.rotaBaxterOp B g = g⁻¹ * B g⁻¹ := rfl

/-- Applying `Group.rotaBaxterOp` twice recovers the original map $B$. -/
@[to_additive (attr := simp, grind =)] theorem Group.rotaBaxterOp_rotaBaxterOp (B : G → G) :
    Group.rotaBaxterOp (Group.rotaBaxterOp B) = B := by
  ext g; rw [Group.rotaBaxterOp_apply, Group.rotaBaxterOp_apply, inv_inv, inv_mul_cancel_left]

/-- If $B$ is a Rota–Baxter operator on $G$, then `Group.rotaBaxterOp B` is also a Rota–Baxter
operator on $G$. -/
@[to_additive] theorem Group.IsRotaBaxterOp.rotaBaxterOp {B : G → G}
    (hB : Group.IsRotaBaxterOp B) : Group.IsRotaBaxterOp (Group.rotaBaxterOp B) := by
  intro g h; simp only [Group.rotaBaxterOp_apply]
  have harg : g * (g⁻¹ * B g⁻¹) * h * (g⁻¹ * B g⁻¹)⁻¹ = B g⁻¹ * h * (B g⁻¹)⁻¹ * g := by
    rw [← mul_assoc g g⁻¹ (B g⁻¹), mul_inv_cancel, one_mul, mul_inv_rev, inv_inv, ← mul_assoc]
  have harg_inv : (B g⁻¹ * h * (B g⁻¹)⁻¹ * g)⁻¹ = g⁻¹ * B g⁻¹ * h⁻¹ * (B g⁻¹)⁻¹ := by
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  rw [harg, harg_inv, ← hB g⁻¹ h⁻¹, mul_assoc (g⁻¹ * B g⁻¹ * h⁻¹) (B g⁻¹)⁻¹ (B g⁻¹ * B h⁻¹),
    inv_mul_cancel_left, mul_assoc (g⁻¹ * B g⁻¹) h⁻¹ (B h⁻¹)]

/-- `Group.rotaBaxterOp B` is a Rota–Baxter operator if and only if $B$ is. -/
@[to_additive] theorem Group.isRotaBaxterOp_rotaBaxterOp_iff {B : G → G} :
    Group.IsRotaBaxterOp (Group.rotaBaxterOp B) ↔ Group.IsRotaBaxterOp B :=
  ⟨fun h ↦ Group.rotaBaxterOp_rotaBaxterOp B ▸ h.rotaBaxterOp, Group.IsRotaBaxterOp.rotaBaxterOp⟩

/-- The opposite of the trivial Rota–Baxter operator $g \mapsto 1$ is group inversion. -/
@[to_additive (attr := simp, grind =)] theorem Group.rotaBaxterOp_const_one :
    Group.rotaBaxterOp (fun _ : G ↦ (1 : G)) = (Inv.inv : G → G) := by ext g; exact mul_one g⁻¹

/-- The opposite of group inversion is the trivial Rota–Baxter operator $g \mapsto 1$. -/
@[to_additive (attr := simp, grind =)] theorem Group.rotaBaxterOp_inv :
    Group.rotaBaxterOp (Inv.inv : G → G) = fun _ : G ↦ (1 : G) := by
  ext g; change g⁻¹ * g⁻¹⁻¹ = 1; rw [inv_inv, inv_mul_cancel]

end BasicAPI

section Equivalence

variable {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂] [Group G₃]

/-- Two operators $B_1 : G_1 \to G_1$ and $B_2 : G_2 \to G_2$ on groups are **equivalent as
Rota–Baxter operators** if $B_1(g) = \varphi^{-1}(B_2(\varphi(g)))$ for some
$\varphi : G_1 \simeq_* G_2$. -/
@[to_additive /-- Two operators $B_1 : G_1 \to G_1$ and $B_2 : G_2 \to G_2$ on additive groups are
**equivalent as Rota–Baxter operators** if $B_1(g) = \varphi^{-1}(B_2(\varphi(g)))$ for some
$\varphi : G_1 \simeq_+ G_2$. -/]
def Group.AreRotaBaxterEquiv (B₁ : G₁ → G₁) (B₂ : G₂ → G₂) : Prop :=
  ∃ φ : G₁ ≃* G₂, ∀ g : G₁, B₁ g = φ.symm (B₂ (φ g))

@[to_additive] theorem Group.areRotaBaxterEquiv_def (B₁ : G₁ → G₁) (B₂ : G₂ → G₂) :
    Group.AreRotaBaxterEquiv B₁ B₂ = ∃ φ : G₁ ≃* G₂, ∀ g : G₁, B₁ g = φ.symm (B₂ (φ g)) := rfl

@[to_additive (attr := simp, grind =)]
theorem Group.areRotaBaxterEquiv_iff {B₁ : G₁ → G₁} {B₂ : G₂ → G₂} :
    Group.AreRotaBaxterEquiv B₁ B₂ ↔ ∃ φ : G₁ ≃* G₂, ∀ g : G₁, B₁ g = φ.symm (B₂ (φ g)) := Iff.rfl

/-- Reflexivity of `Group.AreRotaBaxterEquiv`. -/
@[to_additive] theorem Group.AreRotaBaxterEquiv.refl (B : G₁ → G₁) :
    Group.AreRotaBaxterEquiv B B := ⟨MulEquiv.refl G₁, fun _ ↦ rfl⟩

/-- Symmetry of `Group.AreRotaBaxterEquiv`. -/
@[to_additive] theorem Group.AreRotaBaxterEquiv.symm {B₁ : G₁ → G₁} {B₂ : G₂ → G₂}
    (h : Group.AreRotaBaxterEquiv B₁ B₂) : Group.AreRotaBaxterEquiv B₂ B₁ := by
  obtain ⟨φ, hφ⟩ := h; refine ⟨φ.symm, fun g ↦ ?_⟩
  simpa only [MulEquiv.apply_symm_apply, MulEquiv.symm_symm] using (congrArg φ (hφ (φ.symm g))).symm

/-- Transitivity of `Group.AreRotaBaxterEquiv`. -/
@[to_additive] theorem Group.AreRotaBaxterEquiv.trans {B₁ : G₁ → G₁} {B₂ : G₂ → G₂} {B₃ : G₃ → G₃}
    (h₁₂ : Group.AreRotaBaxterEquiv B₁ B₂) (h₂₃ : Group.AreRotaBaxterEquiv B₂ B₃) :
    Group.AreRotaBaxterEquiv B₁ B₃ := by
  obtain ⟨φ₁₂, h₁₂⟩ := h₁₂; obtain ⟨φ₂₃, h₂₃⟩ := h₂₃
  exact ⟨φ₁₂.trans φ₂₃, fun g ↦ by rw [h₁₂ g, h₂₃ (φ₁₂ g)]; rfl⟩

/-- Backward transport of `Group.IsRotaBaxterOp` along `Group.AreRotaBaxterEquiv`. -/
@[to_additive] theorem Group.AreRotaBaxterEquiv.isRotaBaxterOp {B₁ : G₁ → G₁} {B₂ : G₂ → G₂}
    (h : Group.AreRotaBaxterEquiv B₁ B₂) (hB₂ : Group.IsRotaBaxterOp B₂) :
    Group.IsRotaBaxterOp B₁ := by
  obtain ⟨φ, hφ⟩ := h; intro x y
  rw [hφ x, hφ y, ← map_mul φ.symm, hB₂ (φ x) (φ y), hφ]
  congr 2; simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]

/-- Equivalence of Rota–Baxter operators preserves `Group.IsRotaBaxterOp`. -/
@[to_additive] theorem Group.AreRotaBaxterEquiv.isRotaBaxterOp_iff {B₁ : G₁ → G₁} {B₂ : G₂ → G₂}
    (h : Group.AreRotaBaxterEquiv B₁ B₂) : Group.IsRotaBaxterOp B₁ ↔ Group.IsRotaBaxterOp B₂ :=
  ⟨h.symm.isRotaBaxterOp, h.isRotaBaxterOp⟩

/-- On any nontrivial group $G$, the trivial operator $g \mapsto 1$ and inversion $g \mapsto g^{-1}$
are not equivalent. -/
@[to_additive] theorem Group.not_areRotaBaxterEquiv_const_one_inv [Nontrivial G₁] :
    ¬ Group.AreRotaBaxterEquiv (fun _ : G₁ ↦ (1 : G₁)) (Inv.inv : G₁ → G₁) := by
  rintro ⟨φ, hφ⟩; obtain ⟨g, hg⟩ := exists_ne (1 : G₁)
  have h1 : φ 1 = (φ g)⁻¹ := by simpa only [MulEquiv.apply_symm_apply] using congrArg φ (hφ g)
  rw [map_one, eq_comm, inv_eq_one] at h1
  exact hg (φ.injective (h1.trans (map_one φ).symm))

end Equivalence

section IdempotentAndFactorization

variable {G : Type*} [Group G]

/-- If $\varphi : G \to_* G$ is idempotent, then $g \mapsto (\varphi(g))^{-1}$ is a Rota–Baxter
operator on $G$. -/
@[to_additive]
theorem MonoidHom.isRotaBaxterOp_inv_of_idempotent {φ : G →* G} (hφ : ∀ g : G, φ (φ g) = φ g) :
    Group.IsRotaBaxterOp (fun g : G ↦ (φ g)⁻¹) := fun g h ↦ by
  dsimp only
  rw [inv_inv, map_mul, map_mul, map_mul, map_inv, hφ g, mul_inv_cancel, one_mul, mul_inv_rev]

/-- Additive counterpart of `Subgroup.IsComplement.equiv`: the equivalence $A \simeq S \times T$
inverse to $(s, t) \mapsto s + t$. -/
noncomputable def AddSubgroup.IsComplement.equiv {A : Type*} [AddGroup A] {S T : Set A}
    (hST : AddSubgroup.IsComplement S T) : A ≃ S × T :=
  (Equiv.ofBijective (fun x : S × T ↦ x.1.1 + x.2.1) hST).symm

attribute [to_additive existing] Subgroup.IsComplement.equiv

@[simp, grind =]
theorem AddSubgroup.IsComplement.equiv_symm_apply {A : Type*} [AddGroup A] {S T : Set A}
    (hST : AddSubgroup.IsComplement S T) (x : S × T) : (hST.equiv.symm x : A) = x.1.1 + x.2.1 := rfl

attribute [to_additive existing] Subgroup.IsComplement.equiv_symm_apply

@[simp, grind =]
theorem AddSubgroup.IsComplement.equiv_fst_add_equiv_snd {A : Type*} [AddGroup A] {S T : Set A}
    (hST : AddSubgroup.IsComplement S T) (a : A) : ↑(hST.equiv a).fst + ↑(hST.equiv a).snd = a :=
  (Equiv.ofBijective (fun x : S × T ↦ x.1.1 + x.2.1) hST).right_inv a

attribute [to_additive existing] Subgroup.IsComplement.equiv_fst_mul_equiv_snd

/-- **Exact factorization Rota–Baxter operator** (Guo–Lang–Sheng): for complementary subgroups
$U, V \le G$ (`hUV : U.IsComplement' V`) factoring $g = u_g \cdot v_g$, sends
$g \mapsto v_g^{-1}$. -/
@[to_additive /-- **Exact factorization Rota–Baxter operator** on $(G, +)$: for complementary
additive subgroups $U, V \le G$ (`hUV : U.IsComplement' V`) factoring $g = u_g + v_g$, sends
$g \mapsto -v_g$. -/]
noncomputable def Subgroup.IsComplement'.rotaBaxterOp {U V : Subgroup G}
    (hUV : U.IsComplement' V) (g : G) : G := ((hUV.equiv g).2 : G)⁻¹

@[to_additive]
theorem Subgroup.IsComplement'.rotaBaxterOp_def {U V : Subgroup G} (hUV : U.IsComplement' V) :
    hUV.rotaBaxterOp = fun g ↦ ((hUV.equiv g).2 : G)⁻¹ := rfl

@[to_additive (attr := simp, grind =)]
theorem Subgroup.IsComplement'.rotaBaxterOp_apply {U V : Subgroup G} (hUV : U.IsComplement' V)
    (g : G) : hUV.rotaBaxterOp g = ((hUV.equiv g).2 : G)⁻¹ := rfl

/-- Evaluation of `Subgroup.IsComplement'.rotaBaxterOp` on $u \cdot v$ with $u \in U, v \in V$. -/
@[to_additive]
theorem Subgroup.IsComplement'.rotaBaxterOp_mul_of_mem {U V : Subgroup G}
    (hUV : U.IsComplement' V) {u v : G} (hu : u ∈ U) (hv : v ∈ V) :
    hUV.rotaBaxterOp (u * v) = v⁻¹ := by
  have heq : hUV.equiv (u * v) = (⟨u, hu⟩, ⟨v, hv⟩) := (hUV.equiv.eq_symm_apply).mp rfl
  rw [Subgroup.IsComplement'.rotaBaxterOp_apply, heq]

/-- For any exact factorization `hUV : U.IsComplement' V` of $G$, `hUV.rotaBaxterOp` is a
Rota–Baxter operator on $G$. -/
@[to_additive]
theorem Subgroup.IsComplement'.isRotaBaxterOp_rotaBaxterOp {U V : Subgroup G}
    (hUV : U.IsComplement' V) : Group.IsRotaBaxterOp hUV.rotaBaxterOp := by
  intro g h
  set u₁ : U := (hUV.equiv g).1; set v₁ : V := (hUV.equiv g).2
  set u₂ : U := (hUV.equiv h).1; set v₂ : V := (hUV.equiv h).2
  have hg : (u₁ : G) * (v₁ : G) = g := hUV.equiv_fst_mul_equiv_snd g
  have hh : (u₂ : G) * (v₂ : G) = h := hUV.equiv_fst_mul_equiv_snd h
  have hBg : hUV.rotaBaxterOp g = (v₁ : G)⁻¹ := rfl
  have hBh : hUV.rotaBaxterOp h = (v₂ : G)⁻¹ := rfl
  have harg : g * hUV.rotaBaxterOp g * h * (hUV.rotaBaxterOp g)⁻¹ =
      ((u₁ * u₂ : U) : G) * ((v₂ * v₁ : V) : G) := by
    calc
      g * hUV.rotaBaxterOp g * h * (hUV.rotaBaxterOp g)⁻¹
          = ((u₁ : G) * v₁) * (v₁ : G)⁻¹ * ((u₂ : G) * v₂) * v₁ := by rw [hBg, inv_inv, ← hg, ← hh]
      _ = (u₁ : G) * ((u₂ : G) * v₂) * v₁ := by rw [mul_inv_cancel_right]
      _ = ((u₁ * u₂ : U) : G) * ((v₂ * v₁ : V) : G) := by simp only [Subgroup.coe_mul, mul_assoc]
  rw [harg, hBg, hBh, hUV.rotaBaxterOp_mul_of_mem (u₁ * u₂).2 (v₂ * v₁).2, Subgroup.coe_mul,
    mul_inv_rev]

/-- The image of `hUV.rotaBaxterOp` equals the right factor subgroup $V$. -/
@[to_additive (attr := simp, grind =)]
theorem Subgroup.IsComplement'.range_rotaBaxterOp {U V : Subgroup G} (hUV : U.IsComplement' V) :
    Set.range hUV.rotaBaxterOp = (V : Set G) := by
  ext x
  simp only [Set.mem_range, Subgroup.IsComplement'.rotaBaxterOp_apply, SetLike.mem_coe]
  refine ⟨fun ⟨g, hg⟩ ↦ hg ▸ V.inv_mem (hUV.equiv g).2.2, fun hx ↦ ⟨1 * x⁻¹, ?_⟩⟩
  have h := hUV.rotaBaxterOp_mul_of_mem U.one_mem (V.inv_mem hx)
  rwa [Subgroup.IsComplement'.rotaBaxterOp_apply, inv_inv] at h

end IdempotentAndFactorization

end RotaBaxterOperators

/-! ### 2. Abelian and Idempotent Rota–Baxter Endomorphisms of Groups -/

section AbelianAndIdempotentEndomorphisms

section AbelianHom

variable {G H : Type*} [Group G] [Group H]

/-- A group homomorphism $f : G \to_* H$ is **abelian** if $f(x) \cdot f(y) = f(y) \cdot f(x)$ for
all $x, y \in G$. -/
@[to_additive /-- An additive group homomorphism $f : G \to_+ H$ is **abelian** if
$f(x) + f(y) = f(y) + f(x)$ for all $x, y \in G$. -/]
def MonoidHom.IsAbelianHom (f : G →* H) : Prop := ∀ x y : G, f x * f y = f y * f x

@[to_additive]
theorem MonoidHom.isAbelianHom_def (f : G →* H) :
    f.IsAbelianHom = ∀ x y : G, f x * f y = f y * f x := rfl

@[to_additive (attr := simp, grind =)]
theorem MonoidHom.isAbelianHom_iff {f : G →* H} :
    f.IsAbelianHom ↔ ∀ x y : G, f x * f y = f y * f x := Iff.rfl

/-- A group endomorphism $B : G \to_* G$ is a **Rota–Baxter endomorphism** if its underlying map
satisfies `Group.IsRotaBaxterOp`. -/
@[to_additive /-- An additive group endomorphism $B : G \to_+ G$ is a **Rota–Baxter endomorphism**
if its underlying map satisfies `AddGroup.IsRotaBaxterOp`. -/]
def Group.IsRotaBaxterEnd (B : G →* G) : Prop := Group.IsRotaBaxterOp B

@[to_additive]
theorem Group.isRotaBaxterEnd_def (B : G →* G) : Group.IsRotaBaxterEnd B = Group.IsRotaBaxterOp B :=
  rfl

@[to_additive (attr := simp, grind =)]
theorem Group.isRotaBaxterEnd_iff {B : G →* G} : Group.IsRotaBaxterEnd B ↔ Group.IsRotaBaxterOp B :=
  Iff.rfl

/-- Every abelian group endomorphism $f : G \to_* G$ is a Rota–Baxter operator on $G$ (Childs). -/
@[to_additive]
theorem MonoidHom.IsAbelianHom.isRotaBaxterOp {f : G →* G} (hf : f.IsAbelianHom) :
    Group.IsRotaBaxterOp f := fun g h ↦ by
  rw [map_mul, map_mul, map_mul, map_inv, mul_assoc (f g) (f (f g)) (f h), hf (f g) h,
    ← mul_assoc (f g), mul_assoc (f g * f h), mul_inv_cancel, mul_one]

/-- Every abelian group endomorphism $f : G \to_* G$ satisfies `Group.IsRotaBaxterEnd`. -/
@[to_additive]
theorem MonoidHom.IsAbelianHom.isRotaBaxterEnd {f : G →* G} (hf : f.IsAbelianHom) :
    Group.IsRotaBaxterEnd f := hf.isRotaBaxterOp

end AbelianHom

section CosetTransversalAndClassification

variable {G : Type*} [Group G]

/-- A subset $S \subseteq G$ is a **coset transversal** of $N \le G$ if for every $g \in G$, there
exists a unique $s \in S$ with $s = n \cdot g$ for some $n \in N$. -/
@[to_additive /-- A subset $S \subseteq G$ is a **coset transversal** of $N \le (G, +)$ if for every
$g \in G$, there exists a unique $s \in S$ with $s = n + g$ for some $n \in N$. -/]
def Subgroup.IsCosetTransversal (N : Subgroup G) (S : Set G) : Prop :=
  ∀ g : G, ∃! s : G, s ∈ S ∧ ∃ n ∈ N, s = n * g

@[to_additive]
theorem Subgroup.isCosetTransversal_def (N : Subgroup G) (S : Set G) :
    N.IsCosetTransversal S = ∀ g : G, ∃! s : G, s ∈ S ∧ ∃ n ∈ N, s = n * g := rfl

@[to_additive (attr := simp, grind =)]
theorem Subgroup.isCosetTransversal_iff {N : Subgroup G} {S : Set G} :
    N.IsCosetTransversal S ↔ ∀ g : G, ∃! s : G, s ∈ S ∧ ∃ n ∈ N, s = n * g := Iff.rfl

/-- Pointwise coset characterization of `Subgroup.IsCosetTransversal` via `(N : Set G) * {g}`. -/
@[to_additive]
theorem Subgroup.isCosetTransversal_iff_mem_mul {N : Subgroup G} {S : Set G} :
    N.IsCosetTransversal S ↔ ∀ g : G, ∃! s : G, s ∈ S ∧ s ∈ (N : Set G) * {g} := by
  simp only [Subgroup.isCosetTransversal_iff, Set.mem_mul, Set.mem_singleton_iff, exists_eq_left,
    SetLike.mem_coe, eq_comm (b := _ * _)]

/-- `N.IsCosetTransversal S` holds iff $S$ is a right complement to $N$. -/
@[to_additive]
theorem Subgroup.isCosetTransversal_iff_isComplement (N : Subgroup G) (S : Set G) :
    N.IsCosetTransversal S ↔ Subgroup.IsComplement (N : Set G) S := by
  rw [Subgroup.isCosetTransversal_iff, Subgroup.isComplement_iff_existsUnique_mul_inv_mem]
  refine forall_congr' fun g ↦ ?_
  have hmem : ∀ s : G, (∃ n ∈ N, s = n * g) ↔ g * s⁻¹ ∈ (N : Set G) := fun s ↦ by
    rw [SetLike.mem_coe]
    refine ⟨fun ⟨n, hn, hs⟩ ↦ ?_, fun h ↦ ⟨(g * s⁻¹)⁻¹, N.inv_mem h, ?_⟩⟩
    · have hinv : g * s⁻¹ = n⁻¹ := by rw [hs, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
      exact hinv ▸ N.inv_mem hn
    · rw [mul_inv_rev, inv_inv, inv_mul_cancel_right]
  exact ⟨fun ⟨s, ⟨hsS, hsn⟩, huniq⟩ ↦ ⟨⟨s, hsS⟩, (hmem s).mp hsn, fun ⟨t, htS⟩ ht ↦
      Subtype.ext (huniq t ⟨htS, (hmem t).mpr ht⟩)⟩,
    fun ⟨⟨s, hsS⟩, hsN, huniq⟩ ↦ ⟨s, ⟨hsS, (hmem s).mpr hsN⟩, fun t ⟨htS, htn⟩ ↦
      congrArg Subtype.val (huniq ⟨t, htS⟩ ((hmem t).mp htn))⟩⟩

/-- For subgroups $N, S \le G$, `N.IsCosetTransversal S` is equivalent to `N.IsComplement' S`. -/
@[to_additive]
theorem Subgroup.isCosetTransversal_coe_iff_isComplement' (N S : Subgroup G) :
    N.IsCosetTransversal (S : Set G) ↔ N.IsComplement' S :=
  Subgroup.isCosetTransversal_iff_isComplement N (S : Set G)

/-- A map $R : G \to G$ into a coset transversal $S$ of $N$ satisfying $R(g) \in N g$ fixes $S$. -/
@[to_additive]
theorem Subgroup.IsCosetTransversal.apply_eq_self_of_mem {N : Subgroup G} {S : Set G}
    (hNS : N.IsCosetTransversal S) {R : G → G} (hRS : ∀ g : G, R g ∈ S)
    (hcoset : ∀ g : G, ∃ n ∈ N, R g = n * g) {s : G} (hs : s ∈ S) : R s = s :=
  (hNS s).unique ⟨hRS s, hcoset s⟩ ⟨hs, 1, N.one_mem, (one_mul s).symm⟩

/-- Bundled group endomorphism induced by $R : G \to G$ selecting the unique element of a subgroup
coset transversal $S \le G$ in each coset of $N \trianglelefteq G$. -/
@[to_additive /-- Bundled additive group endomorphism induced by $R : G \to G$ selecting the unique
element of an additive subgroup transversal $S \le G$ in each coset of $N \trianglelefteq G$. -/]
def Subgroup.IsCosetTransversal.toMonoidHom {N S : Subgroup G} [hN : N.Normal]
    (hNS : N.IsCosetTransversal (S : Set G)) {R : G → G}
    (hrange : Set.range R = (S : Set G)) (hcoset : ∀ g : G, ∃ n ∈ N, R g = n * g) : G →* G where
  toFun := R
  map_one' := hNS.apply_eq_self_of_mem (fun x ↦ hrange ▸ Set.mem_range_self x) hcoset S.one_mem
  map_mul' g h := by
    have hRS : ∀ x : G, R x ∈ (S : Set G) := fun x ↦ hrange ▸ Set.mem_range_self x
    obtain ⟨n₁, hn₁, hg⟩ := hcoset g; obtain ⟨n₂, hn₂, hh⟩ := hcoset h
    refine (hNS (g * h)).unique ⟨hRS (g * h), hcoset (g * h)⟩ ⟨S.mul_mem (hRS g) (hRS h),
      n₁ * (g * n₂ * g⁻¹), N.mul_mem hn₁ (hN.conj_mem n₂ hn₂ g), ?_⟩
    rw [hg, hh]; simp only [mul_assoc, inv_mul_cancel_left]

@[to_additive (attr := simp, grind =)]
theorem Subgroup.IsCosetTransversal.coe_toMonoidHom {N S : Subgroup G} [N.Normal]
    (hNS : N.IsCosetTransversal (S : Set G)) {R : G → G}
    (hrange : Set.range R = (S : Set G)) (hcoset : ∀ g : G, ∃ n ∈ N, R g = n * g) :
    ⇑(hNS.toMonoidHom hrange hcoset) = R := rfl

/-- **Forward classification of idempotent Rota–Baxter group endomorphisms**
(Catino–Mazzotta–Stefanelli): if $N \trianglelefteq G$ has commutative quotient $G / N$, $S \le G$
satisfies `N.IsCosetTransversal S`, and $R : G \to G$ has range $S$ with $R(g) \in N g$, then $R$
is an idempotent group endomorphism satisfying `Group.IsRotaBaxterOp R`. -/
@[to_additive]
theorem Subgroup.IsCosetTransversal.isRotaBaxterOp_of_quotient_mul_comm
    {N S : Subgroup G} [hN : N.Normal] (hcomm : ∀ x y : G ⧸ N, x * y = y * x)
    (hNS : N.IsCosetTransversal (S : Set G)) {R : G → G}
    (hrange : Set.range R = (S : Set G)) (hcoset : ∀ g : G, ∃ n ∈ N, R g = n * g) :
    (∃ φ : G →* G, ⇑φ = R) ∧ (∀ g : G, R (R g) = R g) ∧ Group.IsRotaBaxterOp R := by
  have hRS : ∀ x : G, R x ∈ (S : Set G) := fun x ↦ hrange ▸ Set.mem_range_self x
  let φ : G →* G := hNS.toMonoidHom hrange hcoset
  have hidem : ∀ g : G, R (R g) = R g := fun g ↦ hNS.apply_eq_self_of_mem hRS hcoset (hRS g)
  have hmk : ∀ x : G, (R x : G ⧸ N) = (x : G ⧸ N) := fun x ↦ by
    obtain ⟨n, hn, hx⟩ := hcoset x
    rw [hx, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).mpr hn, one_mul]
  have hab : φ.IsAbelianHom := fun g h ↦ by
    change R g * R h = R h * R g
    have hq : ((R g * R h : G) : G ⧸ N) = ((R h * R g : G) : G ⧸ N) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, hmk g, hmk h, hcomm]
    have hmemN : (R g * R h)⁻¹ * (R h * R g) ∈ N := QuotientGroup.eq.mp hq
    have hconjN : (R g * R h) * (R h * R g)⁻¹ ∈ N := by
      have hc := hN.conj_mem _ (N.inv_mem hmemN) (R g * R h)
      have heq : (R g * R h) * ((R g * R h)⁻¹ * (R h * R g))⁻¹ * (R g * R h)⁻¹ =
          (R g * R h) * (R h * R g)⁻¹ := by
        rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel_right]
      rwa [heq] at hc
    exact (hNS (R h * R g)).unique
      ⟨S.mul_mem (hRS g) (hRS h), (R g * R h) * (R h * R g)⁻¹, hconjN,
        (inv_mul_cancel_right (R g * R h) (R h * R g)).symm⟩
      ⟨S.mul_mem (hRS h) (hRS g), 1, N.one_mem, (one_mul _).symm⟩
  exact ⟨⟨φ, rfl⟩, hidem, hab.isRotaBaxterOp⟩

/-- Commutator and pointwise coset formulation (`commutator G ≤ N` and `R g ∈ (N : Set G) * {g}`)
of the forward classification of idempotent Rota–Baxter group endomorphisms. -/
@[to_additive]
theorem Subgroup.IsCosetTransversal.isRotaBaxterOp_of_commutator_le
    {N S : Subgroup G} (hcomm : _root_.commutator G ≤ N)
    (hNS : N.IsCosetTransversal (S : Set G)) {R : G → G}
    (hrange : Set.range R = (S : Set G)) (hcoset : ∀ g : G, R g ∈ (N : Set G) * {g}) :
    (∃ φ : G →* G, ⇑φ = R) ∧ (∀ g : G, R (R g) = R g) ∧ Group.IsRotaBaxterOp R := by
  have hN : N.Normal := Subgroup.Normal.of_commutator_le (G := G) hcomm
  have hqcomm : IsMulCommutative (G ⧸ N) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hcomm
  refine hNS.isRotaBaxterOp_of_quotient_mul_comm (fun x y ↦ mul_comm' x y) hrange fun g ↦ ?_
  obtain ⟨n, hn, _, hgx, hEq⟩ := Set.mem_mul.mp (hcoset g)
  rw [Set.mem_singleton_iff.mp hgx] at hEq; exact ⟨n, hn, hEq.symm⟩

/-- Every idempotent Rota–Baxter group endomorphism $R : G \to_* G$ has abelian image. -/
@[to_additive] theorem MonoidHom.isAbelianHom_of_isRotaBaxterOp_of_idempotent {R : G →* G}
    (hRB : Group.IsRotaBaxterOp R) (hidem : ∀ g : G, R (R g) = R g) : R.IsAbelianHom := by
  intro g h; have h1 := hRB g h
  rw [map_mul, map_mul, map_mul, map_inv, hidem g, mul_assoc (R g) (R g) (R h),
    mul_assoc (R g) (R g * R h) (R g)⁻¹] at h1
  exact eq_mul_of_mul_inv_eq (mul_left_cancel h1).symm

/-- If $R : G \to_* G$ is an idempotent Rota–Baxter endomorphism, then $G / \ker(R)$ is abelian. -/
@[to_additive] theorem MonoidHom.quotient_ker_mul_comm_of_isRotaBaxterOp_of_idempotent {R : G →* G}
    (hRB : Group.IsRotaBaxterOp R) (hidem : ∀ g : G, R (R g) = R g) :
    ∀ q₁ q₂ : G ⧸ R.ker, q₁ * q₂ = q₂ * q₁ := by
  have hab := R.isAbelianHom_of_isRotaBaxterOp_of_idempotent hRB hidem
  intro q₁ q₂; refine Quotient.inductionOn₂' q₁ q₂ fun g h ↦ ?_
  change ((g * h : G) : G ⧸ R.ker) = ((h * g : G) : G ⧸ R.ker)
  rw [QuotientGroup.eq, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_mul, hab g h,
    inv_mul_cancel]

/-- If $R : G \to_* G$ is an idempotent Rota–Baxter endomorphism, then $[G, G] \le \ker(R)$. -/
@[to_additive] theorem MonoidHom.commutator_le_ker_of_isRotaBaxterOp_of_idempotent {R : G →* G}
    (hRB : Group.IsRotaBaxterOp R) (hidem : ∀ g : G, R (R g) = R g) :
    _root_.commutator G ≤ R.ker :=
  have hcomm : IsMulCommutative (G ⧸ R.ker) :=
    ⟨⟨R.quotient_ker_mul_comm_of_isRotaBaxterOp_of_idempotent hRB hidem⟩⟩
  Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hcomm

/-- For any idempotent endomorphism $R : G \to_* G$, $R(g) = n \cdot g$ for some $n \in \ker(R)$. -/
@[to_additive] theorem MonoidHom.exists_mem_ker_mul_of_idempotent {R : G →* G}
    (hidem : ∀ g : G, R (R g) = R g) (g : G) : ∃ n ∈ R.ker, R g = n * g := by
  refine ⟨R g * g⁻¹, ?_, (inv_mul_cancel_right (R g) g).symm⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, hidem g, mul_inv_cancel]

/-- Pointwise coset membership $R(g) \in \ker(R) \cdot \{g\}$ for an idempotent $R : G \to_* G$. -/
@[to_additive] theorem MonoidHom.apply_mem_ker_mul_singleton_of_idempotent {R : G →* G}
    (hidem : ∀ g : G, R (R g) = R g) (g : G) : R g ∈ (R.ker : Set G) * {g} := by
  obtain ⟨n, hn, hEq⟩ := R.exists_mem_ker_mul_of_idempotent hidem g
  exact Set.mem_mul.mpr ⟨n, hn, g, rfl, hEq.symm⟩

/-- For any idempotent endomorphism $R : G \to_* G$, `R.range` is a coset transversal of `R.ker`. -/
@[to_additive] theorem MonoidHom.isCosetTransversal_ker_range_of_idempotent {R : G →* G}
    (hidem : ∀ g : G, R (R g) = R g) : R.ker.IsCosetTransversal (R.range : Set G) := by
  intro g; refine ⟨R g, ⟨⟨g, rfl⟩, R.exists_mem_ker_mul_of_idempotent hidem g⟩, ?_⟩
  rintro s ⟨⟨x, rfl⟩, ⟨n, hn, hs⟩⟩
  have hRn : R n = 1 := hn
  rw [← hidem x, hs, map_mul, hRn, one_mul]

/-- For any idempotent group endomorphism $R : G \to_* G$, `R.ker.IsComplement' R.range` holds. -/
@[to_additive] theorem MonoidHom.isComplement'_ker_range_of_idempotent {R : G →* G}
    (hidem : ∀ g : G, R (R g) = R g) : R.ker.IsComplement' R.range :=
  (Subgroup.isCosetTransversal_coe_iff_isComplement' R.ker R.range).mp
    (R.isCosetTransversal_ker_range_of_idempotent hidem)

/-- **Converse classification of idempotent Rota–Baxter group endomorphisms**
(Catino–Mazzotta–Stefanelli): if $R : G \to_* G$ satisfies `Group.IsRotaBaxterOp R` and
$R(R(g)) = R(g)$ for all $g \in G$, then $G / \ker(R)$ is commutative ($[G, G] \le \ker(R)$),
`R.range` is a coset transversal and exact complement of `R.ker`, and $R(g) \in \ker(R) g$. -/
@[to_additive] theorem MonoidHom.idempotent_isRotaBaxterOp_classification {R : G →* G}
    (hRB : Group.IsRotaBaxterOp R) (hidem : ∀ g : G, R (R g) = R g) :
    (∀ q₁ q₂ : G ⧸ R.ker, q₁ * q₂ = q₂ * q₁) ∧ _root_.commutator G ≤ R.ker ∧
      R.ker.IsCosetTransversal (R.range : Set G) ∧ R.ker.IsComplement' R.range ∧
      (∀ g : G, ∃ n ∈ R.ker, R g = n * g) :=
  ⟨R.quotient_ker_mul_comm_of_isRotaBaxterOp_of_idempotent hRB hidem,
    R.commutator_le_ker_of_isRotaBaxterOp_of_idempotent hRB hidem,
    R.isCosetTransversal_ker_range_of_idempotent hidem,
    R.isComplement'_ker_range_of_idempotent hidem,
    R.exists_mem_ker_mul_of_idempotent hidem⟩

end CosetTransversalAndClassification

end AbelianAndIdempotentEndomorphisms

/-! ### 3. Bundled Rota–Baxter Operators and the Bardakov–Gubarev Skew Left Brace -/

section BardakovGubarevSkewBrace

/-- A bundled **Rota–Baxter operator** on an additive group $G$. -/
@[ext]
structure AddGroup.RotaBaxterOp (G : Type*) [AddGroup G] where
  /-- Underlying function of the Rota–Baxter operator. -/
  toFun : G → G
  /-- Proof that `toFun` satisfies `AddGroup.IsRotaBaxterOp`. -/
  isRotaBaxterOp' : AddGroup.IsRotaBaxterOp toFun

namespace AddGroup.RotaBaxterOp

variable {G : Type*} [AddGroup G]

/-- `FunLike` instance for bundled Rota–Baxter operators on an additive group $G$. -/
instance instFunLike : FunLike (AddGroup.RotaBaxterOp G) G G where
  coe R := R.toFun
  coe_injective R₁ R₂ h := by cases R₁; cases R₂; congr

@[simp, grind =]
theorem coe_mk (f : G → G) (hf : AddGroup.IsRotaBaxterOp f) :
    ⇑(AddGroup.RotaBaxterOp.mk f hf) = f := rfl

/-- Every bundled `AddGroup.RotaBaxterOp` satisfies `AddGroup.IsRotaBaxterOp`. -/
theorem isRotaBaxterOp (R : AddGroup.RotaBaxterOp G) : AddGroup.IsRotaBaxterOp R :=
  R.isRotaBaxterOp'

/-- Every bundled additive Rota–Baxter operator maps $0$ to $0$. -/
@[simp, grind =]
theorem map_zero (R : AddGroup.RotaBaxterOp G) : R 0 = 0 := R.isRotaBaxterOp.map_zero

/-- Pointwise subtraction-form Rota–Baxter identity for `R : AddGroup.RotaBaxterOp G`. -/
theorem add_apply_eq_sub (R : AddGroup.RotaBaxterOp G) (a b : G) :
    R a + R b = R (a + R a + b - R a) := R.isRotaBaxterOp.add_apply_eq_sub a b

/-- Subtraction-form negation identity $-R(a) = R(-R(a) - a + R(a))$. -/
theorem neg_apply_eq_sub (R : AddGroup.RotaBaxterOp G) (a : G) :
    -R a = R (-R a - a + R a) := R.isRotaBaxterOp.neg_apply_eq_sub a

variable (G) in
/-- Trivial bundled Rota–Baxter operator $g \mapsto 0$ on $(G, +)$. -/
def constZero : AddGroup.RotaBaxterOp G := ⟨fun _ ↦ 0, AddGroup.isRotaBaxterOp_const_zero⟩

@[simp, grind =] theorem constZero_apply (g : G) : constZero G g = 0 := rfl

variable (G) in
/-- Negation $g \mapsto -g$ bundled as an `AddGroup.RotaBaxterOp`. -/
def neg : AddGroup.RotaBaxterOp G := ⟨Neg.neg, AddGroup.isRotaBaxterOp_neg⟩

@[simp, grind =] theorem neg_apply (g : G) : neg G g = -g := rfl

/-- Default `Inhabited` instance on `AddGroup.RotaBaxterOp G` given by `constZero`. -/
instance instInhabited : Inhabited (AddGroup.RotaBaxterOp G) where default := constZero G

/-- Carrier type for the **Bardakov–Gubarev skew left brace** $B(G, R) = (G, +, \circ_R)$
associated to a bundled Rota–Baxter operator $R$ on a (not necessarily abelian) additive group
$G$. -/
structure SkewBrace (R : AddGroup.RotaBaxterOp G) where
  /-- Underlying element of $G$. -/
  val : G

namespace SkewBrace

@[ext]
theorem ext {R : AddGroup.RotaBaxterOp G} {x y : R.SkewBrace} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

/-- Canonical equivalence between `R.SkewBrace` and the underlying type $G$. -/
def equiv (R : AddGroup.RotaBaxterOp G) : R.SkewBrace ≃ G :=
  ⟨val, fun g ↦ ⟨g⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem equiv_def (R : AddGroup.RotaBaxterOp G) :
    equiv R = ⟨val, fun g ↦ ⟨g⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =] theorem equiv_apply (R : AddGroup.RotaBaxterOp G) (x : R.SkewBrace) :
    equiv R x = x.val := rfl

@[simp, grind =] theorem equiv_symm_apply (R : AddGroup.RotaBaxterOp G) (g : G) :
    (equiv R).symm g = ⟨g⟩ := rfl

/-- `Nontrivial` instance on `R.SkewBrace` inherited from $G$. -/
instance instNontrivial (R : AddGroup.RotaBaxterOp G) [Nontrivial G] : Nontrivial R.SkewBrace :=
  (equiv R).symm.injective.nontrivial

/-- `Fintype` instance on `R.SkewBrace` inherited from $G$. -/
instance instFintype (R : AddGroup.RotaBaxterOp G) [Fintype G] : Fintype R.SkewBrace :=
  Fintype.ofEquiv G (equiv R).symm

/-- `Finite` instance on `R.SkewBrace` inherited from $G$. -/
instance instFinite (R : AddGroup.RotaBaxterOp G) [Finite G] : Finite R.SkewBrace :=
  Finite.of_equiv G (equiv R).symm

/-- Additive group structure on `R.SkewBrace` inherited directly from $(G, +)$. -/
instance instAddGroup (R : AddGroup.RotaBaxterOp G) : AddGroup R.SkewBrace where
  zero := ⟨0⟩; add a b := ⟨a.val + b.val⟩; neg a := ⟨-a.val⟩; sub a b := ⟨a.val - b.val⟩
  nsmul n a := ⟨n • a.val⟩; zsmul n a := ⟨n • a.val⟩
  add_assoc a b c := ext (add_assoc a.val b.val c.val)
  zero_add a := ext (zero_add a.val); add_zero a := ext (add_zero a.val)
  neg_add_cancel a := ext (neg_add_cancel a.val)
  sub_eq_add_neg a b := ext (sub_eq_add_neg a.val b.val)
  nsmul_zero a := ext (zero_nsmul a.val); nsmul_succ n a := ext (succ_nsmul a.val n)
  zsmul_zero' a := ext (zero_zsmul a.val)
  zsmul_succ' n a := ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := ext (SubNegMonoid.zsmul_neg' n a.val)

/-- Bardakov–Gubarev deformed multiplicative group structure on `R.SkewBrace` with product
$(a \cdot b).\mathrm{val} = a + R(a) + b - R(a)$ and inverse
$(a^{-1}).\mathrm{val} = -R(a) - a + R(a)$. -/
instance instGroup (R : AddGroup.RotaBaxterOp G) : Group R.SkewBrace where
  one := ⟨0⟩
  mul a b := ⟨a.val + R a.val + b.val - R a.val⟩
  inv a := ⟨-R a.val - a.val + R a.val⟩
  mul_assoc a b c := ext <| by
    change (a.val + R a.val + b.val - R a.val) + R (a.val + R a.val + b.val - R a.val) + c.val -
        R (a.val + R a.val + b.val - R a.val) =
      a.val + R a.val + (b.val + R b.val + c.val - R b.val) - R a.val
    rw [← R.add_apply_eq_sub a.val b.val]
    simp only [sub_eq_add_neg, neg_add_rev, add_assoc, neg_add_cancel_left]
  one_mul a := ext <| by
    change 0 + R 0 + a.val - R 0 = a.val; rw [R.map_zero, add_zero, zero_add, sub_zero]
  mul_one a := ext <| by
    change a.val + R a.val + 0 - R a.val = a.val; rw [add_zero, add_sub_cancel_right]
  inv_mul_cancel a := ext <| by
    change (-R a.val - a.val + R a.val) + R (-R a.val - a.val + R a.val) + a.val -
        R (-R a.val - a.val + R a.val) = 0
    rw [← R.neg_apply_eq_sub a.val]
    simp only [sub_eq_add_neg, neg_neg, add_assoc, add_neg_cancel_left, zero_add, neg_add_cancel]

@[simp, grind =] theorem val_zero (R : AddGroup.RotaBaxterOp G) : (0 : R.SkewBrace).val = 0 := rfl

@[grind =] theorem val_one (R : AddGroup.RotaBaxterOp G) : (1 : R.SkewBrace).val = 0 := rfl

@[simp, grind =] theorem val_add (R : AddGroup.RotaBaxterOp G) (a b : R.SkewBrace) :
    (a + b).val = a.val + b.val := rfl

@[simp, grind =] theorem val_neg (R : AddGroup.RotaBaxterOp G) (a : R.SkewBrace) :
    (-a).val = -a.val := rfl

@[simp, grind =] theorem val_sub (R : AddGroup.RotaBaxterOp G) (a b : R.SkewBrace) :
    (a - b).val = a.val - b.val := rfl

@[simp, grind =] theorem val_mul (R : AddGroup.RotaBaxterOp G) (a b : R.SkewBrace) :
    (a * b).val = a.val + R a.val + b.val - R a.val := rfl

@[simp, grind =] theorem val_inv (R : AddGroup.RotaBaxterOp G) (a : R.SkewBrace) :
    (a⁻¹).val = -R a.val - a.val + R a.val := rfl

/-- **Bardakov–Gubarev Theorem**: for every Rota–Baxter operator $R$ on a (not necessarily abelian)
additive group $G$, `R.SkewBrace` is unconditionally a skew left brace. -/
instance instSkewLeftBrace (R : AddGroup.RotaBaxterOp G) : SkewLeftBrace R.SkewBrace where
  mul_add a b c := ext <| by
    simp only [val_mul, val_add, val_neg, sub_eq_add_neg, add_assoc, neg_add_cancel_left]

/-- In `R.SkewBrace`, $(\lambda_a(b)).\mathrm{val} = R(a) + b - R(a)$. -/
@[grind =] theorem val_lambdaFun (R : AddGroup.RotaBaxterOp G) (a b : R.SkewBrace) :
    (SkewLeftBrace.lambdaFun a b).val = R a.val + b.val - R a.val := by
  rw [SkewLeftBrace.lambdaFun_apply, val_add, val_neg, val_mul]
  simp only [sub_eq_add_neg, add_assoc, neg_add_cancel_left]

/-- In `R.SkewBrace`, $(a \ast b).\mathrm{val} = R(a) + b - R(a) - b$. -/
@[grind =] theorem val_star (R : AddGroup.RotaBaxterOp G) (a b : R.SkewBrace) :
    (SkewLeftBrace.star a b).val = R a.val + b.val - R a.val - b.val := by
  rw [SkewLeftBrace.star_eq_lambdaFun_sub, val_sub, val_lambdaFun]

end SkewBrace

/-- Every Rota–Baxter operator $R$ on $(G, +)$ induces a group homomorphism
`R.toMulHom : R.SkewBrace →* Multiplicative G` sending `⟨a⟩ ↦ Multiplicative.ofAdd (R a)`. -/
def toMulHom (R : AddGroup.RotaBaxterOp G) : R.SkewBrace →* Multiplicative G where
  toFun x := Multiplicative.ofAdd (R x.val)
  map_one' := by rw [SkewBrace.val_one, R.map_zero, ofAdd_zero]
  map_mul' x y := by rw [SkewBrace.val_mul, ← R.add_apply_eq_sub, ofAdd_add]

theorem toMulHom_def (R : AddGroup.RotaBaxterOp G) :
    R.toMulHom =
      { toFun := fun x ↦ Multiplicative.ofAdd (R x.val)
        map_one' := by rw [SkewBrace.val_one, R.map_zero, ofAdd_zero]
        map_mul' := fun x y ↦ by rw [SkewBrace.val_mul, ← R.add_apply_eq_sub, ofAdd_add] } := rfl

@[simp, grind =] theorem toMulHom_apply (R : AddGroup.RotaBaxterOp G) (x : R.SkewBrace) :
    R.toMulHom x = Multiplicative.ofAdd (R x.val) := rfl

@[simp, grind =] theorem toAdd_toMulHom (R : AddGroup.RotaBaxterOp G) (x : R.SkewBrace) :
    (R.toMulHom x).toAdd = R x.val := rfl

/-- On the Bardakov–Gubarev skew left brace `R.SkewBrace`, the induced map `x ↦ ⟨R x.val⟩` is
also a Rota–Baxter operator on the multiplicative group `(R.SkewBrace, *)`. -/
theorem isRotaBaxterOp_skewBrace (R : AddGroup.RotaBaxterOp G) :
    Group.IsRotaBaxterOp (fun x : R.SkewBrace ↦ (⟨R x.val⟩ : R.SkewBrace)) := by
  intro x y; apply SkewBrace.ext; dsimp only
  have hmul : R.toMulHom (x * ⟨R x.val⟩ * y * (⟨R x.val⟩ : R.SkewBrace)⁻¹) =
      R.toMulHom x * R.toMulHom ⟨R x.val⟩ * R.toMulHom y * (R.toMulHom ⟨R x.val⟩)⁻¹ := by
    rw [map_mul, map_mul, map_mul, map_inv]
  have htoAdd := congrArg Multiplicative.toAdd hmul
  simp only [toAdd_mul, toAdd_inv, toAdd_toMulHom] at htoAdd
  rw [htoAdd, SkewBrace.val_mul, sub_eq_add_neg]

/-- An additive group isomorphism $\varphi : G_1 \simeq_+ G_2$ intertwining Rota–Baxter operators
$R_1$ and $R_2$ ($R_1(g) = \varphi^{-1}(R_2(\varphi(g)))$) induces an explicit skew left brace
isomorphism `R₁.SkewBrace ≃ R₂.SkewBrace`. -/
def skewBraceEquivOfAddEquiv {G₁ G₂ : Type*} [AddGroup G₁] [AddGroup G₂]
    (R₁ : AddGroup.RotaBaxterOp G₁) (R₂ : AddGroup.RotaBaxterOp G₂) (φ : G₁ ≃+ G₂)
    (hφ : ∀ g : G₁, R₁ g = φ.symm (R₂ (φ g))) :
    SkewLeftBraceEquiv R₁.SkewBrace R₂.SkewBrace where
  toFun x := ⟨φ x.val⟩; invFun y := ⟨φ.symm y.val⟩
  left_inv x := SkewBrace.ext (φ.symm_apply_apply x.val)
  right_inv y := SkewBrace.ext (φ.apply_symm_apply y.val)
  map_add' x y := SkewBrace.ext (map_add φ x.val y.val)
  map_mul' x y := SkewBrace.ext <| by
    have hx : φ (R₁ x.val) = R₂ (φ x.val) := by rw [hφ x.val, φ.apply_symm_apply]
    simp only [SkewBrace.val_mul, map_sub, map_add, hx]

theorem skewBraceEquivOfAddEquiv_def {G₁ G₂ : Type*} [AddGroup G₁] [AddGroup G₂]
    (R₁ : AddGroup.RotaBaxterOp G₁) (R₂ : AddGroup.RotaBaxterOp G₂) (φ : G₁ ≃+ G₂)
    (hφ : ∀ g : G₁, R₁ g = φ.symm (R₂ (φ g))) :
    skewBraceEquivOfAddEquiv R₁ R₂ φ hφ =
      { toFun := fun x ↦ ⟨φ x.val⟩, invFun := fun y ↦ ⟨φ.symm y.val⟩
        left_inv := fun x ↦ SkewBrace.ext (φ.symm_apply_apply x.val)
        right_inv := fun y ↦ SkewBrace.ext (φ.apply_symm_apply y.val)
        map_add' := fun x y ↦ SkewBrace.ext (map_add φ x.val y.val)
        map_mul' := (skewBraceEquivOfAddEquiv R₁ R₂ φ hφ).map_mul' } := rfl

@[simp, grind =] theorem skewBraceEquivOfAddEquiv_apply {G₁ G₂ : Type*} [AddGroup G₁] [AddGroup G₂]
    (R₁ : AddGroup.RotaBaxterOp G₁) (R₂ : AddGroup.RotaBaxterOp G₂) (φ : G₁ ≃+ G₂)
    (hφ : ∀ g : G₁, R₁ g = φ.symm (R₂ (φ g))) (x : R₁.SkewBrace) :
    skewBraceEquivOfAddEquiv R₁ R₂ φ hφ x = ⟨φ x.val⟩ := rfl

@[simp, grind =] theorem skewBraceEquivOfAddEquiv_symm_apply {G₁ G₂ : Type*} [AddGroup G₁]
    [AddGroup G₂] (R₁ : AddGroup.RotaBaxterOp G₁) (R₂ : AddGroup.RotaBaxterOp G₂) (φ : G₁ ≃+ G₂)
    (hφ : ∀ g : G₁, R₁ g = φ.symm (R₂ (φ g))) (y : R₂.SkewBrace) :
    (skewBraceEquivOfAddEquiv R₁ R₂ φ hφ).symm y = ⟨φ.symm y.val⟩ := rfl

@[simp, grind =] theorem skewBraceEquivOfAddEquiv_refl (R : AddGroup.RotaBaxterOp G) :
    skewBraceEquivOfAddEquiv R R (AddEquiv.refl G) (fun _ ↦ rfl) =
      SkewLeftBraceEquiv.refl R.SkewBrace := SkewLeftBraceEquiv.ext fun _ ↦ rfl

@[simp, grind =] theorem skewBraceEquivOfAddEquiv_trans {G₁ G₂ G₃ : Type*} [AddGroup G₁]
    [AddGroup G₂] [AddGroup G₃] (R₁ : AddGroup.RotaBaxterOp G₁) (R₂ : AddGroup.RotaBaxterOp G₂)
    (R₃ : AddGroup.RotaBaxterOp G₃) (φ₁₂ : G₁ ≃+ G₂) (φ₂₃ : G₂ ≃+ G₃)
    (h₁₂ : ∀ g : G₁, R₁ g = φ₁₂.symm (R₂ (φ₁₂ g))) (h₂₃ : ∀ g : G₂, R₂ g = φ₂₃.symm (R₃ (φ₂₃ g))) :
    (skewBraceEquivOfAddEquiv R₁ R₂ φ₁₂ h₁₂).trans (skewBraceEquivOfAddEquiv R₂ R₃ φ₂₃ h₂₃) =
      skewBraceEquivOfAddEquiv R₁ R₃ (φ₁₂.trans φ₂₃) (fun g ↦ by rw [h₁₂ g, h₂₃ (φ₁₂ g)]; rfl) :=
  SkewLeftBraceEquiv.ext fun _ ↦ rfl

/-- Equivalent bundled additive Rota–Baxter operators $R_1$ and $R_2$ induce a skew left brace
isomorphism `R₁.SkewBrace ≃ R₂.SkewBrace`. -/
noncomputable def _root_.AddGroup.AreRotaBaxterEquiv.skewBraceEquiv {G₁ G₂ : Type*}
    [AddGroup G₁] [AddGroup G₂] {R₁ : AddGroup.RotaBaxterOp G₁} {R₂ : AddGroup.RotaBaxterOp G₂}
    (h : AddGroup.AreRotaBaxterEquiv R₁ R₂) : SkewLeftBraceEquiv R₁.SkewBrace R₂.SkewBrace :=
  skewBraceEquivOfAddEquiv R₁ R₂ h.choose h.choose_spec

namespace SkewBrace

/-- In `R.SkewBrace`, every additively normal subbrace is automatically a left ideal ($\lambda_a$
acts via inner conjugation by $R(a)$ in $(G, +)$). -/
theorem isLeftIdeal_of_addNormal (R : AddGroup.RotaBaxterOp G)
    {S : SkewLeftBrace.Subbrace R.SkewBrace} (hS : S.toAddSubgroup.Normal) : S.IsLeftIdeal := by
  intro a x hx
  have hconj : SkewLeftBrace.lambdaFun a x = ⟨R a.val⟩ + x + -⟨R a.val⟩ :=
    ext (by rw [val_lambdaFun, val_add, val_add, val_neg, ← sub_eq_add_neg])
  rw [hconj]; exact hS.conj_mem x hx ⟨R a.val⟩

/-- **Subbrace ideal criterion in $B(G, R)$** (Bardakov–Gubarev): a subbrace $S$ of `R.SkewBrace`
is an ideal if and only if $S$ is normal in `(R.SkewBrace, +)` and normal in `(R.SkewBrace, *)`
($\lambda$-invariance is automatic). -/
theorem isIdeal_subbrace_iff (R : AddGroup.RotaBaxterOp G)
    (S : SkewLeftBrace.Subbrace R.SkewBrace) :
    S.IsIdeal ↔ S.toAddSubgroup.Normal ∧ S.toSubgroup.Normal := by
  rw [SkewLeftBrace.Subbrace.isIdeal_iff, SkewLeftBrace.Subbrace.isStrongLeftIdeal_iff]
  exact ⟨fun ⟨⟨_, hadd⟩, hmul⟩ ↦ ⟨hadd, hmul⟩,
    fun ⟨hadd, hmul⟩ ↦ ⟨⟨isLeftIdeal_of_addNormal R hadd, hadd⟩, hmul⟩⟩

/-- **Subset ideal criterion in $B(G, R)$** (Bardakov–Gubarev): a subset
$I \subseteq R.\mathrm{SkewBrace}$ is the carrier of a `SkewLeftBrace.Ideal R.SkewBrace` if and
only if $I$ is simultaneously the carrier of a normal `AddSubgroup R.SkewBrace` and the carrier of
a normal `Subgroup R.SkewBrace`. -/
theorem exists_ideal_coe_eq_iff (R : AddGroup.RotaBaxterOp G) (I : Set R.SkewBrace) :
    (∃ J : SkewLeftBrace.Ideal R.SkewBrace, (J : Set R.SkewBrace) = I) ↔
      (∃ A : AddSubgroup R.SkewBrace, A.Normal ∧ (A : Set R.SkewBrace) = I) ∧
        (∃ M : Subgroup R.SkewBrace, M.Normal ∧ (M : Set R.SkewBrace) = I) := by
  constructor
  · rintro ⟨J, rfl⟩
    exact ⟨⟨J.toAddSubgroup, J.instNormalToAddSubgroup, rfl⟩,
      ⟨J.toSubgroup, J.instNormalToSubgroup, rfl⟩⟩
  · rintro ⟨⟨A, hAnorm, hA⟩, ⟨M, hMnorm, hM⟩⟩
    have memA : ∀ {x : R.SkewBrace}, x ∈ I → x ∈ A := fun hx ↦ SetLike.mem_coe.mp (hA.symm ▸ hx)
    have memM : ∀ {x : R.SkewBrace}, x ∈ I → x ∈ M := fun hx ↦ SetLike.mem_coe.mp (hM.symm ▸ hx)
    let S : SkewLeftBrace.Subbrace R.SkewBrace :=
      { carrier := I, zero_mem' := hA ▸ A.zero_mem
        add_mem' := fun hx hy ↦ hA ▸ A.add_mem (memA hx) (memA hy)
        neg_mem' := fun hx ↦ hA ▸ A.neg_mem (memA hx)
        mul_mem' := fun hx hy ↦ hM ▸ M.mul_mem (memM hx) (memM hy)
        inv_mem' := fun hx ↦ hM ▸ M.inv_mem (memM hx) }
    have hSA : S.toAddSubgroup = A := SetLike.ext (Set.ext_iff.mp hA.symm)
    have hSM : S.toSubgroup = M := SetLike.ext (Set.ext_iff.mp hM.symm)
    have hSideal : S.IsIdeal :=
      (isIdeal_subbrace_iff R S).mpr ⟨hSA.symm ▸ hAnorm, hSM.symm ▸ hMnorm⟩
    exact ⟨SkewLeftBrace.Ideal.ofSubbrace S hSideal, rfl⟩

end SkewBrace

end AddGroup.RotaBaxterOp

end BardakovGubarevSkewBrace

/-! ### 4. Nontrivial Positive and Negative Witnesses on `Equiv.Perm (Fin 3)` -/

section NontrivialWitnesses

/-- Positive witness on `Equiv.Perm (Fin 3)`: group inversion satisfies `Group.IsRotaBaxterOp`. -/
theorem Group.isRotaBaxterOp_inv_perm_fin3 :
    Group.IsRotaBaxterOp (Inv.inv : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3)) :=
  Group.isRotaBaxterOp_inv

/-- Negative witness on `Equiv.Perm (Fin 3)`: the identity map does not satisfy
`Group.IsRotaBaxterOp` because $S_3$ is non-abelian. -/
theorem Group.not_isRotaBaxterOp_id_perm_fin3 :
    ¬ Group.IsRotaBaxterOp (id : Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3)) := by
  rw [Group.isRotaBaxterOp_id_iff]
  intro hcomm
  let s₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have h0 : (s₁ * s₂) 0 = (s₂ * s₁) 0 :=
    congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) (hcomm s₁ s₂)
  revert h0; decide

/-- Non-vacuity witness: there exists a nontrivial group $G$ and a non-constant Rota–Baxter
operator $B : G \to G$. -/
theorem Group.exists_nontrivial_isRotaBaxterOp :
    ∃ (G : Type) (inst : Group G) (B : G → G),
      Nontrivial G ∧ B ≠ (fun _ ↦ 1) ∧ @Group.IsRotaBaxterOp G inst B := by
  refine ⟨Equiv.Perm (Fin 3), inferInstance, Inv.inv,
    ⟨⟨1, Equiv.swap 0 1, by decide⟩⟩, ?_, Group.isRotaBaxterOp_inv_perm_fin3⟩
  intro h
  have h1 : (Equiv.swap (0 : Fin 3) 1)⁻¹ = 1 := congrFun h (Equiv.swap 0 1)
  revert h1; decide

/-- Non-tautology witness: there exists a nontrivial group $G$ and a map $B : G \to G$ with
$B(1) = 1$ that does not satisfy `Group.IsRotaBaxterOp`. -/
theorem Group.exists_nontrivial_not_isRotaBaxterOp :
    ∃ (G : Type) (inst : Group G) (B : G → G),
      Nontrivial G ∧ B 1 = 1 ∧ ¬ @Group.IsRotaBaxterOp G inst B :=
  ⟨Equiv.Perm (Fin 3), inferInstance, id, ⟨⟨1, Equiv.swap 0 1, by decide⟩⟩, rfl,
    Group.not_isRotaBaxterOp_id_perm_fin3⟩

/-- Concrete nontrivial non-trivial Bardakov–Gubarev skew left brace witness on
`Additive (Equiv.Perm (Fin 3))` associated to the negation Rota–Baxter operator. -/
theorem AddGroup.RotaBaxterOp.exists_nontrivial_skewBrace_not_isTrivial :
    ∃ (G : Type) (inst : AddGroup G) (R : @AddGroup.RotaBaxterOp G inst),
      Nontrivial R.SkewBrace ∧ ¬ SkewLeftBrace.IsTrivial R.SkewBrace := by
  refine ⟨Additive (Equiv.Perm (Fin 3)), inferInstance, AddGroup.RotaBaxterOp.neg _,
    ⟨⟨⟨Additive.ofMul 1⟩, ⟨Additive.ofMul (Equiv.swap 0 1)⟩, fun h ↦ by
      have h1 : (1 : Equiv.Perm (Fin 3)) = Equiv.swap 0 1 :=
        Additive.ofMul.injective (congrArg SkewBrace.val h)
      revert h1; decide⟩⟩, ?_⟩
  rw [SkewLeftBrace.isTrivial_iff]
  intro htriv
  let s₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hval := congrArg SkewBrace.val (htriv ⟨Additive.ofMul s₁⟩ ⟨Additive.ofMul s₂⟩)
  simp only [SkewBrace.val_mul, SkewBrace.val_add, AddGroup.RotaBaxterOp.neg_apply,
    sub_eq_add_neg, neg_neg, add_assoc, add_neg_cancel_left] at hval
  have h0 : (s₂ * s₁) 0 = (s₁ * s₂) 0 :=
    congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0) (Additive.toMul.injective hval)
  revert h0; decide

end NontrivialWitnesses
