module

public import PaperLib.Algebra.SkewBrace.Simple

import Mathlib.GroupTheory.Perm.Fin

/-!
# Right Ideals, Kernel Subbrace, Sum–Product Identities, and Global Commutators

This module develops structural infrastructure for skew left braces (`SkewLeftBrace`) building on
`Basic`, `Subbrace`, `Series`, `Nilpotency`, and `Simple`:

1. **Right ideals**: `SkewLeftBrace.Subbrace.IsRightIdeal`, its star-subgroup and $\lambda$-action
   characterizations, decomposition of ideals into strong left ideals and right ideals, and
   trivial-brace ideal closure.
2. **Fixed subbrace extensions and $\lambda$-kernel subbrace**: additional characterizations and
   left-ideal property of `SkewLeftBrace.fixSubbrace` ($\mathrm{Fix}(A)$), the $\lambda$-kernel
   subbrace `SkewLeftBrace.kerLambda` ($\ker \lambda$), its right-ideal and triviality properties,
   and lattice bridges to `SkewLeftBrace.socle` and `SkewLeftBrace.center`.
3. **Triviality on additive generating sets**: characterizations of `IsTrivial S` for a subbrace
   $S$ and verification of triviality from pairwise vanishing of the star product on an additive
   generating set.
4. **Sum–product identities and global factorizations**: coincidence of pointwise sums and products
   for left ideals and ideals, and equivalence between additive and multiplicative global
   factorizations (`AddSubgroup.IsFactorization` and `Subgroup.IsFactorization`) when either
   subbrace factor is a left ideal.
5. **Global commutator ideal decomposition**: unconditional proof (without finiteness hypotheses)
   that $[A, A]^A = A \ast A + [A, A]_+ = A \ast A + [A, A]_\bullet$.
6. **Domain-authentic `[Nontrivial]` separation witnesses**: separation of $B \ast B$ from
   $[B, B]^B$ on the trivial skew left brace over $S_3$, and mutual separation of
   `IsRightIdeal` from `IsLeftIdeal` and `IsStrongLeftIdeal` on an $8$-element skew left brace.

## Main declarations

- `SkewLeftBrace.Subbrace.IsRightIdeal`, `SkewLeftBrace.Subbrace.isRightIdeal_def`,
  `SkewLeftBrace.Subbrace.isRightIdeal_iff`, `SkewLeftBrace.Subbrace.IsRightIdeal.star_mem`,
  `SkewLeftBrace.Subbrace.isRightIdeal_iff_starSubgroup_le`,
  `SkewLeftBrace.Subbrace.isRightIdeal_iff_lambdaFun_sub_mem`,
  `SkewLeftBrace.Subbrace.isIdeal_iff_isStrongLeftIdeal_and_isRightIdeal`,
  `SkewLeftBrace.Subbrace.IsIdeal.isRightIdeal`, `SkewLeftBrace.Subbrace.isRightIdeal_bot`,
  `SkewLeftBrace.Subbrace.isRightIdeal_top`, `SkewLeftBrace.Subbrace.IsRightIdeal.inf`,
  `SkewLeftBrace.Subbrace.isLeftIdeal_of_isTrivial`,
  `SkewLeftBrace.Subbrace.isRightIdeal_of_isTrivial`, `SkewLeftBrace.Ideal.isRightIdeal`.
- `SkewLeftBrace.mem_fixSubbrace_iff_star_eq_zero`,
  `SkewLeftBrace.mul_eq_add_of_mem_fixSubbrace`, `SkewLeftBrace.isLeftIdeal_fixSubbrace`,
  `SkewLeftBrace.kerLambda`, `SkewLeftBrace.kerLambda_def`, `SkewLeftBrace.mem_kerLambda_iff`,
  `SkewLeftBrace.mem_kerLambda_iff_star_eq_zero`, `SkewLeftBrace.mem_kerLambda_iff_mul_eq_add`,
  `SkewLeftBrace.kerLambda_toSubgroup_eq_ker`, `SkewLeftBrace.instNormalToSubgroupKerLambda`,
  `SkewLeftBrace.isRightIdeal_kerLambda`, `SkewLeftBrace.isTrivial_kerLambda`,
  `SkewLeftBrace.socle_toAddSubgroup_eq_kerLambda_inf_center`,
  `SkewLeftBrace.socle_toSubbrace_le_kerLambda`,
  `SkewLeftBrace.center_toSubgroup_eq_socle_inf_center`,
  `SkewLeftBrace.center_toSubbrace_eq_socle_inf_fixSubbrace`,
  `SkewLeftBrace.center_toSubbrace_le_fixSubbrace`.
- `SkewLeftBrace.Subbrace.isTrivial_iff_mul_eq_add`,
  `SkewLeftBrace.Subbrace.isTrivial_iff_lambdaFun_eq`,
  `SkewLeftBrace.Subbrace.isTrivial_iff_forall_mem`,
  `SkewLeftBrace.Subbrace.isTrivial_of_addSubgroup_closure`.
- `SkewLeftBrace.set_add_eq_set_mul_of_isLeftIdeal`,
  `SkewLeftBrace.coe_add_eq_coe_mul_of_isLeftIdeal`,
  `SkewLeftBrace.Subbrace.coe_add_eq_coe_mul_of_isLeftIdeal`,
  `SkewLeftBrace.Ideal.coe_add_set_comm`, `SkewLeftBrace.Ideal.coe_mul_set_comm`,
  `SkewLeftBrace.Ideal.coe_add_subgroup_comm`, `SkewLeftBrace.Ideal.coe_mul_subgroup_comm`,
  `SkewLeftBrace.Ideal.coe_add_subgroup_eq_coe_mul`,
  `SkewLeftBrace.Subbrace.isFactorization_add_iff_mul_of_isLeftIdeal_right`,
  `SkewLeftBrace.Subbrace.isFactorization_add_iff_mul_of_isLeftIdeal_left`.
- `SkewLeftBrace.idealCommutator_top_top_toAddSubgroup`,
  `SkewLeftBrace.coe_idealCommutator_top_top_eq_add_addCommSubgroup`,
  `SkewLeftBrace.coe_addCommSubgroup_univ_eq_coe_commutator_of_isTrivial`,
  `SkewLeftBrace.coe_idealCommutator_top_top_eq_mul_commutator`,
  `SkewLeftBrace.idealCommutator_top_top_toSubgroup`,
  `SkewLeftBrace.coe_idealCommutator_top_top_eq_add_commutator`.
- `SkewLeftBrace.sym3_rightPower_eq_bot_and_idealCommutator_ne_bot`,
  `SkewLeftBrace.exists_nontrivial_rightPower_eq_bot_idealCommutator_ne_bot`,
  `SkewLeftBrace.exists_nontrivial_rightIdeal_not_isLeftIdeal`,
  `SkewLeftBrace.exists_nontrivial_strongLeftIdeal_not_isRightIdeal`.
-/

public section

open scoped Pointwise

/-! ### 1. Right Ideals of a Skew Left Brace -/

section RightIdeals

namespace SkewLeftBrace

open PaperLib (SkewLeftBraceHom SkewLeftBraceEquiv)
open PaperLib.SkewLeftBrace

variable {A : Type*} [SkewLeftBrace A]

namespace Subbrace

open PaperLib.SkewLeftBrace.Subbrace

/-- A subbrace $S$ of a skew left brace $A$ is a **right ideal** if $x \ast a \in S$ for all
$x \in S$ and $a \in A$. -/
def IsRightIdeal (S : Subbrace A) : Prop := ∀ x ∈ S, ∀ a : A, star x a ∈ S

/-- Elementwise characterization of `SkewLeftBrace.Subbrace.IsRightIdeal`. -/
@[simp, grind =]
theorem isRightIdeal_iff (S : Subbrace A) :
    IsRightIdeal S ↔ ∀ x ∈ S, ∀ a : A, star x a ∈ S := Iff.rfl

/-- Definitional equality for `SkewLeftBrace.Subbrace.IsRightIdeal`. -/
theorem isRightIdeal_def (S : Subbrace A) :
    IsRightIdeal S = (∀ x ∈ S, ∀ a : A, star x a ∈ S) := propext (isRightIdeal_iff S)

/-- Applying the right-ideal property to $x \in S$ and $a \in A$. -/
theorem IsRightIdeal.star_mem {S : Subbrace A} (hS : IsRightIdeal S) {x : A} (hx : x ∈ S)
    (a : A) : star x a ∈ S := hS x hx a

/-- $S$ is a right ideal of $A$ if and only if $S \ast A \le S_+$. -/
theorem isRightIdeal_iff_starSubgroup_le (S : Subbrace A) :
    IsRightIdeal S ↔ starSubgroup (S : Set A) Set.univ ≤ S.toAddSubgroup := by
  rw [isRightIdeal_iff, starSubgroup_le_iff]
  exact ⟨fun h x hx a _ ↦ h x hx a, fun h x hx a ↦ h x hx a (Set.mem_univ a)⟩

/-- $S$ is a right ideal of $A$ if and only if $\lambda_x(a) - a \in S$ for all $x \in S$ and
$a \in A$. -/
theorem isRightIdeal_iff_lambdaFun_sub_mem (S : Subbrace A) :
    IsRightIdeal S ↔ ∀ x ∈ S, ∀ a : A, lambdaFun x a - a ∈ S := by
  simp_rw [isRightIdeal_iff, star_eq_lambdaFun_sub]

/-- A subbrace $S$ is an ideal of $A$ if and only if it is both a strong left ideal and a right
ideal. -/
theorem isIdeal_iff_isStrongLeftIdeal_and_isRightIdeal (S : Subbrace A) :
    S.IsIdeal ↔ S.IsStrongLeftIdeal ∧ IsRightIdeal S := by
  rw [isIdeal_iff_star_mem, isRightIdeal_iff]

/-- Every ideal subbrace is a right ideal. -/
theorem IsIdeal.isRightIdeal {S : Subbrace A} (hS : S.IsIdeal) : IsRightIdeal S :=
  ((isIdeal_iff_isStrongLeftIdeal_and_isRightIdeal S).mp hS).2

/-- The trivial subbrace $\bot$ is a right ideal. -/
theorem isRightIdeal_bot : IsRightIdeal (⊥ : Subbrace A) := fun x hx a ↦ by
  rw [mem_bot.mp hx, star_zero_left]
  exact mem_bot.mpr rfl

/-- The improper subbrace $\top$ is a right ideal. -/
theorem isRightIdeal_top : IsRightIdeal (⊤ : Subbrace A) := fun _ _ _ ↦ mem_top _

/-- The intersection of two right ideals is a right ideal. -/
theorem IsRightIdeal.inf {S T : Subbrace A} (hS : IsRightIdeal S) (hT : IsRightIdeal T) :
    IsRightIdeal (S ⊓ T) := fun x hx a ↦ ⟨hS x hx.1 a, hT x hx.2 a⟩

/-- In a trivial skew left brace, every subbrace is a left ideal. -/
theorem isLeftIdeal_of_isTrivial (h : IsTrivial A) (S : Subbrace A) : S.IsLeftIdeal := by
  rw [isLeftIdeal_iff]
  intro a x hx
  rw [lambdaFun_apply, isTrivial_iff.mp h a x, neg_add_cancel_left]
  exact hx

/-- In a trivial skew left brace, every subbrace is a right ideal. -/
theorem isRightIdeal_of_isTrivial (h : IsTrivial A) (S : Subbrace A) : IsRightIdeal S := by
  rw [isRightIdeal_iff]
  intro x _ a
  rw [isTrivial_iff_star_eq_zero.mp h x a]
  exact S.zero_mem'

end Subbrace

/-- Every bundled ideal $I$ of $A$ is a right ideal as a subbrace. -/
theorem Ideal.isRightIdeal (I : Ideal A) : Subbrace.IsRightIdeal I.toSubbrace :=
  fun _ hu a ↦ I.star_mem_right hu a

end SkewLeftBrace

end RightIdeals

/-! ### 2. Fixed Subbrace Extensions and Lambda-Kernel Subbrace $\ker \lambda$ -/

section FixAndKerLambda

namespace SkewLeftBrace

open PaperLib (SkewLeftBraceHom SkewLeftBraceEquiv)
open PaperLib.SkewLeftBrace

variable {A : Type*} [SkewLeftBrace A]

/-- Star-product characterization of membership in `SkewLeftBrace.fixSubbrace`:
$a \in \mathrm{Fix}(A) \iff \forall b \in A,\; b \ast a = 0$. -/
theorem mem_fixSubbrace_iff_star_eq_zero {a : A} :
    a ∈ fixSubbrace A ↔ ∀ b : A, star b a = 0 := by
  rw [mem_fixSubbrace_iff]
  exact forall_congr' fun b ↦ by rw [star_eq_lambdaFun_sub, sub_eq_zero]

/-- For $a \in \mathrm{Fix}(A)$ and any $b \in A$, $b \cdot a = b + a$. -/
theorem mul_eq_add_of_mem_fixSubbrace {a : A} (ha : a ∈ fixSubbrace A) (b : A) :
    b * a = b + a := by
  rw [mul_eq_add_lambdaFun, mem_fixSubbrace_iff.mp ha b]

variable (A) in
/-- The fixed subbrace $\mathrm{Fix}(A)$ is a left ideal of $A$. -/
theorem isLeftIdeal_fixSubbrace : (fixSubbrace A).IsLeftIdeal :=
  fun a _ hx ↦ by rwa [mem_fixSubbrace_iff.mp hx a]

variable (A) in
/-- The **$\lambda$-kernel subbrace** $\ker(\lambda) = \{a \in A \mid \forall b \in A,\;
\lambda_a(b) = b\}$ of a skew left brace $A$, bundled as a subbrace. -/
def kerLambda : Subbrace A where
  carrier := {a : A | ∀ b : A, lambdaFun a b = b}
  zero_mem' b := lambdaFun_zero b
  add_mem' {x y} hx hy b := by
    have hxy : x + y = x * y := by rw [mul_eq_add_lambdaFun, hx y]
    rw [hxy, lambdaFun_mul, hy b, hx b]
  neg_mem' {x} hx b := by
    have hinv_act : ∀ c : A, lambdaFun x⁻¹ c = c := fun c ↦ by
      have h := congrArg (lambdaFun x⁻¹) (hx c)
      rw [lambdaFun_inv_self] at h
      exact h.symm
    have hinv : x⁻¹ = -x := by rw [inv_eq_lambdaFun_inv_neg, hinv_act (-x)]
    rw [← hinv, hinv_act b]
  mul_mem' {x y} hx hy b := by rw [lambdaFun_mul, hy b, hx b]
  inv_mem' {x} hx b := by
    have h := congrArg (lambdaFun x⁻¹) (hx b)
    rw [lambdaFun_inv_self] at h
    exact h.symm

/-- Membership characterization of `SkewLeftBrace.kerLambda`. -/
@[simp, grind =]
theorem mem_kerLambda_iff {a : A} :
    a ∈ kerLambda A ↔ ∀ b : A, lambdaFun a b = b := Iff.rfl

variable (A) in
/-- Definitional equality for `SkewLeftBrace.kerLambda`. -/
theorem kerLambda_def :
    (kerLambda A : Set A) = {a : A | ∀ b : A, lambdaFun a b = b} := by
  ext a
  exact mem_kerLambda_iff

/-- Star-product characterization of membership in `SkewLeftBrace.kerLambda`:
$a \in \ker(\lambda) \iff \forall b \in A,\; a \ast b = 0$. -/
theorem mem_kerLambda_iff_star_eq_zero {a : A} :
    a ∈ kerLambda A ↔ ∀ b : A, star a b = 0 := by
  rw [mem_kerLambda_iff]
  exact forall_congr' fun b ↦ by rw [star_eq_lambdaFun_sub, sub_eq_zero]

/-- Multiplicative characterization of membership in `SkewLeftBrace.kerLambda`:
$a \in \ker(\lambda) \iff \forall b \in A,\; a \cdot b = a + b$. -/
theorem mem_kerLambda_iff_mul_eq_add {a : A} :
    a ∈ kerLambda A ↔ ∀ b : A, a * b = a + b := by
  rw [mem_kerLambda_iff]
  exact forall_congr' fun b ↦ by rw [mul_eq_add_lambdaFun, add_right_inj]

variable (A) in
/-- The underlying multiplicative subgroup of `kerLambda A` equals the kernel of the homomorphism
`SkewLeftBrace.lambda`. -/
theorem kerLambda_toSubgroup_eq_ker : (kerLambda A).toSubgroup = (lambda (A := A)).ker := by
  ext a
  rw [Subbrace.mem_toSubgroup, mem_kerLambda_iff, MonoidHom.mem_ker]
  constructor
  · intro h
    apply Multiplicative.toAdd.injective
    ext b
    change lambdaFun a b = b
    exact h b
  · intro h b
    have hb : (lambda a).toAdd b = b :=
      congrArg (fun f : Multiplicative (AddAut A) ↦ f.toAdd b) h
    rw [lambdaFun_apply, ← lambda_apply, hb]

/-- The underlying multiplicative subgroup of `kerLambda A` is normal in $(A, \cdot)$. -/
instance instNormalToSubgroupKerLambda : (kerLambda A).toSubgroup.Normal := by
  rw [kerLambda_toSubgroup_eq_ker]
  exact MonoidHom.normal_ker (lambda (A := A))

variable (A) in
/-- The $\lambda$-kernel subbrace $\ker(\lambda)$ is a right ideal of $A$. -/
theorem isRightIdeal_kerLambda : Subbrace.IsRightIdeal (kerLambda A) := fun x hx a ↦ by
  rw [mem_kerLambda_iff_star_eq_zero.mp hx a]
  exact (kerLambda A).zero_mem'

variable (A) in
/-- The $\lambda$-kernel subbrace $\ker(\lambda)$ is a trivial skew left brace. -/
theorem isTrivial_kerLambda : IsTrivial (kerLambda A) := by
  rw [isTrivial_iff]
  intro x y
  exact Subtype.ext (mem_kerLambda_iff_mul_eq_add.mp x.2 y.1)

variable (A) in
/-- Additive-subgroup identification of the socle:
$\mathrm{Soc}(A)_+ = \ker(\lambda)_+ \sqcap Z(A, +)$. -/
theorem socle_toAddSubgroup_eq_kerLambda_inf_center :
    (socle A).toAddSubgroup = (kerLambda A).toAddSubgroup ⊓ AddSubgroup.center A := by
  ext a
  rw [Ideal.mem_toAddSubgroup, mem_socle_iff, AddSubgroup.mem_inf, Subbrace.mem_toAddSubgroup,
    mem_kerLambda_iff, AddSubgroup.mem_center_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun _ ↦ eq_comm

variable (A) in
/-- The socle is contained in $\ker(\lambda)$ as a subbrace. -/
theorem socle_toSubbrace_le_kerLambda : (socle A).toSubbrace ≤ kerLambda A :=
  fun _ ha ↦ (mem_socle_iff.mp ha).1

variable (A) in
/-- Multiplicative-subgroup identification of the center:
$\zeta(A)_\times = \mathrm{Soc}(A)_\times \sqcap Z(A, \cdot)$. -/
theorem center_toSubgroup_eq_socle_inf_center :
    (center A).toSubgroup = (socle A).toSubgroup ⊓ Subgroup.center A := by
  ext a
  rw [Ideal.mem_toSubgroup, mem_center_iff, Subgroup.mem_inf, Ideal.mem_toSubgroup, mem_socle_iff,
    Subgroup.mem_center_iff, and_assoc]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun _ ↦ eq_comm

variable (A) in
/-- Subbrace identification of the center via the socle and fixed subbrace:
$\zeta(A) = \mathrm{Soc}(A) \sqcap \mathrm{Fix}(A)$. -/
theorem center_toSubbrace_eq_socle_inf_fixSubbrace :
    (center A).toSubbrace = (socle A).toSubbrace ⊓ fixSubbrace A := by
  ext a
  rw [Ideal.mem_toSubbrace, mem_center_iff_star_eq_zero, Subbrace.mem_inf, Ideal.mem_toSubbrace,
    mem_socle_iff_star_eq_zero, mem_fixSubbrace_iff_star_eq_zero]
  tauto

variable (A) in
/-- The center is contained in $\mathrm{Fix}(A)$ as a subbrace. -/
theorem center_toSubbrace_le_fixSubbrace : (center A).toSubbrace ≤ fixSubbrace A := by
  rw [center_toSubbrace_eq_socle_inf_fixSubbrace]
  exact inf_le_right

end SkewLeftBrace

end FixAndKerLambda

/-! ### 3. Triviality of Subbraces on Additive Generating Sets -/

section SubbraceTriviality

namespace SkewLeftBrace.Subbrace

open PaperLib (SkewLeftBraceHom SkewLeftBraceEquiv)
open PaperLib.SkewLeftBrace
open PaperLib.SkewLeftBrace.Subbrace

variable {A : Type*} [SkewLeftBrace A]

/-- A subbrace $S$ of $A$ is trivial if and only if $x \cdot y = x + y$ for all $x, y \in S$. -/
theorem isTrivial_iff_mul_eq_add {S : Subbrace A} :
    IsTrivial S ↔ ∀ x ∈ S, ∀ y ∈ S, x * y = x + y := by
  rw [isTrivial_iff]
  constructor
  · intro h x hx y hy
    exact congrArg Subtype.val (h ⟨x, hx⟩ ⟨y, hy⟩)
  · intro h x y
    exact Subtype.ext (h x.1 x.2 y.1 y.2)

/-- A subbrace $S$ of $A$ is trivial if and only if $\lambda_x(y) = y$ for all $x, y \in S$. -/
theorem isTrivial_iff_lambdaFun_eq {S : Subbrace A} :
    IsTrivial S ↔ ∀ x ∈ S, ∀ y ∈ S, lambdaFun x y = y := by
  rw [isTrivial_iff_mul_eq_add]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦
    forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
  rw [mul_eq_add_lambdaFun, add_right_inj]

/-- A subbrace $S$ of $A$ is trivial if and only if $x \ast y = 0$ for all $x, y \in S$. -/
theorem isTrivial_iff_forall_mem {S : Subbrace A} :
    IsTrivial S ↔ ∀ x ∈ S, ∀ y ∈ S, star x y = 0 := by
  rw [isTrivial_iff_lambdaFun_eq]
  refine forall_congr' fun x ↦ imp_congr_right fun _ ↦
    forall_congr' fun y ↦ imp_congr_right fun _ ↦ ?_
  rw [star_eq_lambdaFun_sub, sub_eq_zero]

/-- **Generating-set triviality criterion**: if a subbrace $S$ of $A$ is generated as an additive
subgroup by $G \subseteq S$ and $x \ast y = 0$ for all $x, y \in G$, then $S$ is a trivial skew left
brace. -/
theorem isTrivial_of_addSubgroup_closure {S : Subbrace A} {G : Set A}
    (hGS : G ⊆ S) (hgen : AddSubgroup.closure G = S.toAddSubgroup)
    (hstar : ∀ x ∈ G, ∀ y ∈ G, star x y = 0) : IsTrivial S := by
  have hstep1 : ∀ x ∈ G, ∀ v ∈ S, lambdaFun x v = v := by
    intro x hx
    let L : AddSubgroup A :=
      { carrier := {y : A | lambdaFun x y = y}
        zero_mem' := lambdaFun_zero_right x
        add_mem' := fun {y₁ y₂} hy₁ hy₂ ↦ by
          change lambdaFun x (y₁ + y₂) = y₁ + y₂
          rw [lambdaFun_add, hy₁, hy₂]
        neg_mem' := fun {y} hy ↦ by
          change lambdaFun x (-y) = -y
          rw [lambdaFun_neg, hy] }
    have hGL : G ⊆ (L : Set A) := fun y hy ↦ by
      change lambdaFun x y = y
      exact sub_eq_zero.mp (star_eq_lambdaFun_sub x y ▸ hstar x hx y hy)
    have hSL : S.toAddSubgroup ≤ L := hgen ▸ (AddSubgroup.closure_le (K := L)).mpr hGL
    exact fun v hv ↦ hSL hv
  let K : AddSubgroup S :=
    { carrier := {u : S | ∀ v : S, lambdaFun (u : A) (v : A) = (v : A)}
      zero_mem' := fun v ↦ lambdaFun_zero (v : A)
      add_mem' := fun {u₁ u₂} hu₁ hu₂ v ↦ by
        have hmul : (u₁ : A) + (u₂ : A) = (u₁ : A) * (u₂ : A) := by
          rw [mul_eq_add_lambdaFun, hu₁ u₂]
        change lambdaFun ((u₁ : A) + (u₂ : A)) (v : A) = (v : A)
        rw [hmul, lambdaFun_mul, hu₂ v, hu₁ v]
      neg_mem' := fun {u} hu v ↦ by
        have hinv_act : ∀ w : S, lambdaFun (u : A)⁻¹ (w : A) = (w : A) := fun w ↦ by
          have h := congrArg (lambdaFun (u : A)⁻¹) (hu w)
          rw [lambdaFun_inv_self] at h
          exact h.symm
        have hinv : (u : A)⁻¹ = -(u : A) := by
          rw [inv_eq_lambdaFun_inv_neg]
          exact hinv_act (-u)
        change lambdaFun (-(u : A)) (v : A) = (v : A)
        rw [← hinv]
        exact hinv_act v }
  have hGK : G ⊆ (K.map S.subtype.toAddMonoidHom : Set A) := fun x hx ↦
    ⟨⟨x, hGS hx⟩, fun v ↦ hstep1 x hx v.1 v.2, rfl⟩
  have hSK : S.toAddSubgroup ≤ K.map S.subtype.toAddMonoidHom :=
    hgen ▸ (AddSubgroup.closure_le (K := K.map S.subtype.toAddMonoidHom)).mpr hGK
  rw [isTrivial_iff_lambdaFun_eq]
  intro u hu v hv
  obtain ⟨w, hwK, hwEq⟩ := hSK hu
  have hwVal : (w : A) = u := hwEq
  rw [← hwVal]
  exact hwK ⟨v, hv⟩

end SkewLeftBrace.Subbrace

end SubbraceTriviality

/-! ### 4. Sum–Product Identities for Left Ideals and Global Factorizations -/

section SumProductAndFactorizations

namespace SkewLeftBrace

open PaperLib (SkewLeftBraceHom SkewLeftBraceEquiv)
open PaperLib.SkewLeftBrace

variable {A : Type*} [SkewLeftBrace A]

/-- For any subset $X \subseteq A$ and any left ideal $S$ of $A$, $X + S = X \cdot S$. -/
theorem set_add_eq_set_mul_of_isLeftIdeal (X : Set A) {S : Subbrace A} (hS : S.IsLeftIdeal) :
    X + (S : Set A) = X * (S : Set A) := by
  ext z
  simp only [Set.mem_add, Set.mem_mul, SetLike.mem_coe]
  constructor
  · rintro ⟨x, hx, s, hs, rfl⟩
    exact ⟨x, hx, lambdaFun x⁻¹ s, hS x⁻¹ s hs, (add_eq_mul_lambdaFun_inv x s).symm⟩
  · rintro ⟨x, hx, s, hs, rfl⟩
    exact ⟨x, hx, lambdaFun x s, hS x s hs, (mul_eq_add_lambdaFun x s).symm⟩

/-- For any multiplicative subgroup $M \le (A, \cdot)$ and any left ideal $S$ of $A$,
$M + S = M \cdot S$. -/
theorem coe_add_eq_coe_mul_of_isLeftIdeal {M : Subgroup A} {S : Subbrace A} (hS : S.IsLeftIdeal) :
    (M : Set A) + (S : Set A) = (M : Set A) * (S : Set A) :=
  set_add_eq_set_mul_of_isLeftIdeal (M : Set A) hS

/-- For any subbrace $S_1$ and any left ideal $S_2$ of $A$, $S_1 + S_2 = S_1 \cdot S_2$. -/
theorem Subbrace.coe_add_eq_coe_mul_of_isLeftIdeal {S₁ S₂ : Subbrace A} (h₂ : S₂.IsLeftIdeal) :
    (S₁ : Set A) + (S₂ : Set A) = (S₁ : Set A) * (S₂ : Set A) :=
  set_add_eq_set_mul_of_isLeftIdeal (S₁ : Set A) h₂

/-- For an ideal $I$ of $A$ and any subset $X \subseteq A$, $I + X = X + I$. -/
theorem Ideal.coe_add_set_comm (I : Ideal A) (X : Set A) :
    (I : Set A) + X = X + (I : Set A) := by
  ext z
  simp only [Set.mem_add, SetLike.mem_coe]
  constructor
  · rintro ⟨u, hu, x, hx, rfl⟩
    refine ⟨x, hx, -x + u + -(-x), I.add_conj_mem hu (-x), ?_⟩
    simp only [neg_neg, add_assoc, add_neg_cancel_left]
  · rintro ⟨x, hx, u, hu, rfl⟩
    refine ⟨x + u + -x, I.add_conj_mem hu x, x, hx, ?_⟩
    simp only [add_assoc, neg_add_cancel, add_zero]

/-- For an ideal $I$ of $A$ and any subset $X \subseteq A$, $I \cdot X = X \cdot I$. -/
theorem Ideal.coe_mul_set_comm (I : Ideal A) (X : Set A) :
    (I : Set A) * X = X * (I : Set A) := by
  ext z
  simp only [Set.mem_mul, SetLike.mem_coe]
  constructor
  · rintro ⟨u, hu, x, hx, rfl⟩
    refine ⟨x, hx, x⁻¹ * u * x⁻¹⁻¹, I.mul_conj_mem hu x⁻¹, ?_⟩
    group
  · rintro ⟨x, hx, u, hu, rfl⟩
    refine ⟨x * u * x⁻¹, I.mul_conj_mem hu x, x, hx, ?_⟩
    group

/-- For an ideal $I$ of $A$ and any multiplicative subgroup $M \le (A, \cdot)$, $I + M = M + I$. -/
theorem Ideal.coe_add_subgroup_comm (I : Ideal A) (M : Subgroup A) :
    (I : Set A) + (M : Set A) = (M : Set A) + (I : Set A) :=
  Ideal.coe_add_set_comm I (M : Set A)

/-- For an ideal $I$ of $A$ and any multiplicative subgroup $M \le (A, \cdot)$,
$I \cdot M = M \cdot I$. -/
theorem Ideal.coe_mul_subgroup_comm (I : Ideal A) (M : Subgroup A) :
    (I : Set A) * (M : Set A) = (M : Set A) * (I : Set A) :=
  Ideal.coe_mul_set_comm I (M : Set A)

/-- For an ideal $I$ of $A$ and any multiplicative subgroup $M \le (A, \cdot)$,
$I + M = I \cdot M$. -/
theorem Ideal.coe_add_subgroup_eq_coe_mul (I : Ideal A) (M : Subgroup A) :
    (I : Set A) + (M : Set A) = (I : Set A) * (M : Set A) := by
  rw [Ideal.coe_add_subgroup_comm I M, ← I.coe_toSubbrace,
    set_add_eq_set_mul_of_isLeftIdeal (M : Set A) I.isIdeal_toSubbrace.1.1,
    I.coe_toSubbrace, ← Ideal.coe_mul_subgroup_comm I M]

/-- When $S_2$ is a left ideal of $A$, $S_1$ and $S_2$ form an additive factorization of $(A, +)$
if and only if they form a multiplicative factorization of $(A, \cdot)$. -/
theorem Subbrace.isFactorization_add_iff_mul_of_isLeftIdeal_right {S₁ S₂ : Subbrace A}
    (h₂ : S₂.IsLeftIdeal) :
    S₁.toAddSubgroup.IsFactorization S₂.toAddSubgroup ↔
      S₁.toSubgroup.IsFactorization S₂.toSubgroup := by
  rw [AddSubgroup.isFactorization_iff, Subgroup.isFactorization_iff, S₁.coe_toAddSubgroup,
    S₂.coe_toAddSubgroup, S₁.coe_toSubgroup, S₂.coe_toSubgroup,
    Subbrace.coe_add_eq_coe_mul_of_isLeftIdeal h₂]

/-- When $S_1$ is a left ideal of $A$, $S_1$ and $S_2$ form an additive factorization of $(A, +)$
if and only if they form a multiplicative factorization of $(A, \cdot)$. -/
theorem Subbrace.isFactorization_add_iff_mul_of_isLeftIdeal_left {S₁ S₂ : Subbrace A}
    (h₁ : S₁.IsLeftIdeal) :
    S₁.toAddSubgroup.IsFactorization S₂.toAddSubgroup ↔
      S₁.toSubgroup.IsFactorization S₂.toSubgroup := by
  rw [AddSubgroup.isFactorization_comm,
    Subbrace.isFactorization_add_iff_mul_of_isLeftIdeal_right h₁,
    Subgroup.isFactorization_comm]

end SkewLeftBrace

end SumProductAndFactorizations

/-! ### 5. Global Commutator Ideal Decomposition -/

section GlobalCommutatorDecomposition

namespace SkewLeftBrace

open PaperLib (SkewLeftBraceHom SkewLeftBraceEquiv)
open PaperLib.SkewLeftBrace

variable (A : Type*) [SkewLeftBrace A]

/-- Additive-subgroup decomposition of the global commutator ideal $[A, A]^A$:
$([A, A]^A)_+ = (A \ast A)_+ \sqcup [A, A]_+$. -/
theorem idealCommutator_top_top_toAddSubgroup :
    (idealCommutator (⊤ : Ideal A) ⊤).toAddSubgroup =
      (rightPower A 1).toAddSubgroup ⊔ addCommSubgroup (Set.univ : Set A) Set.univ := by
  set R1 : AddSubgroup A := (rightPower A 1).toAddSubgroup
  set Cadd : AddSubgroup A := addCommSubgroup (Set.univ : Set A) Set.univ
  have hR1_eq : R1 = starSubgroup (Set.univ : Set A) Set.univ := by
    rw [show R1 = (rightPower A 1).toAddSubgroup from rfl, toAddSubgroup_rightPower_succ 0,
      rightPower_zero]
    rfl
  have hlam : ∀ a : A, ∀ x ∈ R1 ⊔ Cadd, lambdaFun a x ∈ R1 ⊔ Cadd := by
    intro a
    let L : AddSubgroup A :=
      { carrier := {x : A | lambdaFun a x ∈ R1 ⊔ Cadd}
        zero_mem' := by
          change lambdaFun a 0 ∈ R1 ⊔ Cadd
          rw [lambdaFun_zero_right]
          exact zero_mem _
        add_mem' := fun {u v} hu hv ↦ by
          change lambdaFun a (u + v) ∈ R1 ⊔ Cadd
          rw [lambdaFun_add]
          exact add_mem hu hv
        neg_mem' := fun {u} hu ↦ by
          change lambdaFun a (-u) ∈ R1 ⊔ Cadd
          rw [lambdaFun_neg]
          exact neg_mem hu }
    have hR1_le : R1 ≤ L := fun u hu ↦
      AddSubgroup.mem_sup_left ((rightPower A 1).lambdaFun_mem a hu)
    have hCadd_le : Cadd ≤ L := fun v hv ↦ by
      have hmap : Cadd.map (lambdaAddAut a).toAddMonoidHom = Cadd := by
        rw [map_addCommSubgroup]
        have hsurj : (⇑(lambdaAddAut a).toAddMonoidHom) '' (Set.univ : Set A) = Set.univ :=
          Set.image_univ_of_surjective (lambdaAddAut a).surjective
        rw [hsurj]
      have hmem : lambdaFun a v ∈ Cadd := by
        rw [← hmap]
        exact ⟨v, hv, rfl⟩
      exact AddSubgroup.mem_sup_right hmem
    exact fun x hx ↦ (sup_le hR1_le hCadd_le) hx
  let S : Subbrace A := Subbrace.ofLambdaInvariant (R1 ⊔ Cadd) hlam
  have hS_norm : S.toAddSubgroup.Normal := AddSubgroup.sup_normal R1 Cadd
  have hS_ideal : S.IsIdeal := by
    rw [Subbrace.isIdeal_iff_star_mem, Subbrace.isStrongLeftIdeal_iff]
    refine ⟨⟨Subbrace.isLeftIdeal_ofLambdaInvariant (R1 ⊔ Cadd) hlam, hS_norm⟩, fun w _ a ↦ ?_⟩
    exact AddSubgroup.mem_sup_left (hR1_eq.symm ▸ star_mem_starSubgroup (Set.mem_univ w)
      (Set.mem_univ a))
  let K : Ideal A := Ideal.ofSubbrace S hS_ideal
  have hK_add : K.toAddSubgroup = R1 ⊔ Cadd := rfl
  have hle1 : idealCommutator (⊤ : Ideal A) ⊤ ≤ K := by
    rw [idealCommutator_le_iff, hK_add]
    have htop_set : ((⊤ : Ideal A) : Set A) = Set.univ := rfl
    rw [htop_set, ← hR1_eq]
    exact ⟨le_sup_left, le_sup_left, le_sup_right⟩
  have hle2 : R1 ⊔ Cadd ≤ (idealCommutator (⊤ : Ideal A) ⊤).toAddSubgroup := by
    have htop_set : ((⊤ : Ideal A) : Set A) = Set.univ := rfl
    refine sup_le ?_ ?_
    · rw [hR1_eq, ← htop_set]
      exact (idealCommutator_le_iff.mp (le_refl (idealCommutator (⊤ : Ideal A) ⊤))).1
    · change addCommSubgroup (Set.univ : Set A) Set.univ ≤
        (idealCommutator (⊤ : Ideal A) ⊤).toAddSubgroup
      rw [← htop_set]
      exact (idealCommutator_le_iff.mp (le_refl (idealCommutator (⊤ : Ideal A) ⊤))).2.2
  exact le_antisymm (fun _ hx ↦ hle1 hx) hle2

/-- Additive setwise decomposition of the global commutator ideal:
$[A, A]^A = A \ast A + [A, A]_+$. -/
theorem coe_idealCommutator_top_top_eq_add_addCommSubgroup :
    ((idealCommutator (⊤ : Ideal A) ⊤ : Ideal A) : Set A) =
      (rightPower A 1 : Set A) + (addCommSubgroup (Set.univ : Set A) Set.univ : Set A) := by
  rw [← Ideal.coe_toAddSubgroup, idealCommutator_top_top_toAddSubgroup]
  exact AddSubgroup.add_normal (rightPower A 1).toAddSubgroup
    (addCommSubgroup (Set.univ : Set A) Set.univ)

/-- In any trivial skew left brace $B$, the additive commutator subgroup $[B, B]_+$ and the
multiplicative derived subgroup $[B, B]_\bullet$ have the same underlying set. -/
theorem coe_addCommSubgroup_univ_eq_coe_commutator_of_isTrivial {B : Type*} [SkewLeftBrace B]
    (hB : IsTrivial B) :
    (addCommSubgroup (Set.univ : Set B) Set.univ : Set B) = (_root_.commutator B : Set B) := by
  let e : Multiplicative B ≃* B :=
    { toFun := Multiplicative.toAdd
      invFun := Multiplicative.ofAdd
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun x y ↦ (isTrivial_iff.mp hB x.toAdd y.toAdd).symm }
  have hcomm_map :
      Subgroup.map e.toMonoidHom ⁅(⊤ : Subgroup (Multiplicative B)), ⊤⁆ =
        _root_.commutator B := by
    rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ e.surjective]
    rfl
  ext b
  change Multiplicative.ofAdd b ∈
      ⁅Subgroup.closure (Multiplicative.toAdd ⁻¹' (Set.univ : Set B)),
        Subgroup.closure (Multiplicative.toAdd ⁻¹' (Set.univ : Set B))⁆ ↔
    b ∈ _root_.commutator B
  rw [Set.preimage_univ, Subgroup.closure_univ, ← hcomm_map]
  constructor
  · intro hb
    exact ⟨Multiplicative.ofAdd b, hb, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact hx

/-- Multiplicative setwise decomposition of the global commutator ideal:
$[A, A]^A = (A \ast A) \cdot [A, A]_\bullet$. -/
theorem coe_idealCommutator_top_top_eq_mul_commutator :
    ((idealCommutator (⊤ : Ideal A) ⊤ : Ideal A) : Set A) =
      (rightPower A 1 : Set A) * (_root_.commutator A : Set A) := by
  let R1 : Ideal A := rightPower A 1
  let Q := A ⧸ R1.toAddSubgroup
  let π : SkewLeftBraceHom A Q := Ideal.Quotient.mk R1
  have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective R1
  have hQ_triv : IsTrivial Q := by
    rw [isTrivial_iff_star_eq_zero]
    intro x y
    obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨b, rfl⟩ := hsurj y
    rw [← π.map_star, Ideal.Quotient.mk_eq_zero_iff]
    rw [← Ideal.mem_toAddSubgroup, toAddSubgroup_rightPower_succ 0, rightPower_zero]
    exact star_mem_starSubgroup (Ideal.mem_top a) (Set.mem_univ b)
  have hmap_add :
      (addCommSubgroup (Set.univ : Set A) Set.univ).map π.toAddMonoidHom =
        addCommSubgroup (Set.univ : Set Q) Set.univ := by
    rw [_root_.SkewLeftBraceHom.map_addCommSubgroup π, Set.image_univ_of_surjective hsurj]
  have hmap_mul : (_root_.commutator A).map π.toMonoidHom = _root_.commutator Q := by
    change Subgroup.map π.toMonoidHom ⁅(⊤ : Subgroup A), ⊤⁆ = ⁅(⊤ : Subgroup Q), ⊤⁆
    rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ hsurj]
  have hset_Q :
      ((addCommSubgroup (Set.univ : Set A) Set.univ).map π.toAddMonoidHom : Set Q) =
        ((_root_.commutator A).map π.toMonoidHom : Set Q) := by
    rw [hmap_add, hmap_mul, coe_addCommSubgroup_univ_eq_coe_commutator_of_isTrivial hQ_triv]
  rw [coe_idealCommutator_top_top_eq_add_addCommSubgroup]
  ext x
  have hiff_add :
      x ∈ (R1 : Set A) + (addCommSubgroup (Set.univ : Set A) Set.univ : Set A) ↔
        π x ∈ (addCommSubgroup (Set.univ : Set A) Set.univ).map π.toAddMonoidHom := by
    simp only [Set.mem_add, SetLike.mem_coe, AddSubgroup.mem_map,
      SkewLeftBraceHom.toAddMonoidHom_apply]
    constructor
    · rintro ⟨r, hr, c, hc, rfl⟩
      refine ⟨c, hc, ?_⟩
      rw [π.map_add, (Ideal.Quotient.mk_eq_zero_iff R1).mpr hr, zero_add]
    · rintro ⟨c, hc, hpc⟩
      refine ⟨x - c, ?_, c, hc, sub_add_cancel x c⟩
      rw [← Ideal.Quotient.mk_eq_zero_iff R1, π.map_sub, hpc, sub_self]
  have hiff_mul :
      x ∈ (R1 : Set A) * (_root_.commutator A : Set A) ↔
        π x ∈ (_root_.commutator A).map π.toMonoidHom := by
    simp only [Set.mem_mul, SetLike.mem_coe, Subgroup.mem_map,
      SkewLeftBraceHom.toMonoidHom_apply]
    constructor
    · rintro ⟨r, hr, c, hc, rfl⟩
      refine ⟨c, hc, ?_⟩
      rw [π.map_mul, (Ideal.Quotient.mk_eq_one_iff R1).mpr hr, one_mul]
    · rintro ⟨c, hc, hpc⟩
      refine ⟨x * c⁻¹, ?_, c, hc, inv_mul_cancel_right x c⟩
      rw [← Ideal.Quotient.mk_eq_one_iff R1, π.map_mul, π.map_inv, hpc, mul_inv_cancel]
  rw [hiff_add, hiff_mul]
  exact Set.ext_iff.mp hset_Q (π x)

/-- Multiplicative-subgroup decomposition of the global commutator ideal:
$([A, A]^A)_\times = (A \ast A)_\times \sqcup [A, A]_\bullet$. -/
theorem idealCommutator_top_top_toSubgroup :
    (idealCommutator (⊤ : Ideal A) ⊤).toSubgroup =
      (rightPower A 1).toSubgroup ⊔ _root_.commutator A := by
  apply SetLike.coe_injective
  rw [Ideal.coe_toSubgroup, coe_idealCommutator_top_top_eq_mul_commutator]
  exact (Subgroup.mul_normal (rightPower A 1).toSubgroup (_root_.commutator A)).symm

/-- Mixed additive-multiplicative decomposition of the global commutator ideal:
$[A, A]^A = A \ast A + [A, A]_\bullet$. -/
theorem coe_idealCommutator_top_top_eq_add_commutator :
    ((idealCommutator (⊤ : Ideal A) ⊤ : Ideal A) : Set A) =
      (rightPower A 1 : Set A) + (_root_.commutator A : Set A) := by
  rw [coe_idealCommutator_top_top_eq_mul_commutator,
    ← Ideal.coe_add_subgroup_eq_coe_mul (rightPower A 1) (_root_.commutator A)]

end SkewLeftBrace

end GlobalCommutatorDecomposition

/-! ### 6. Domain-Authentic Nontrivial Separation Witnesses -/

section Witnesses

namespace SkewLeftBrace

open PaperLib (SkewLeftBraceHom SkewLeftBraceEquiv)
open PaperLib.SkewLeftBrace

/-- **Concrete separation witness ($B \ast B$ vs. $[B, B]^B$)**: on the trivial skew left brace
$B = \mathrm{Triv}(S_3)$, the star square $B^{(2)} = B \ast B$ vanishes whereas the global
commutator ideal $[B, B]^B$ is nonzero. -/
theorem sym3_rightPower_eq_bot_and_idealCommutator_ne_bot :
    let B := TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))
    rightPower B 1 = ⊥ ∧ idealCommutator (⊤ : Ideal B) ⊤ ≠ ⊥ := by
  dsimp only
  set B := TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))
  have htriv : IsTrivial B := TrivialSkewLeftBrace.isTrivial
  have hR1 : rightPower B 1 = ⊥ := by
    apply Ideal.toAddSubgroup_injective
    rw [toAddSubgroup_rightPower, rightSeries_succ, rightSeries_zero, AddSubgroup.closure_univ,
      Ideal.toAddSubgroup_bot]
    exact isTrivial_iff_starSubgroup_univ_eq_bot.mp htriv
  have hne : idealCommutator (⊤ : Ideal B) ⊤ ≠ ⊥ := by
    intro hbot
    let s1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let s2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let x : B := TrivialSkewLeftBrace.ofAdd (Additive.ofMul s1)
    let y : B := TrivialSkewLeftBrace.ofAdd (Additive.ofMul s2)
    have hmem : x + y - x - y ∈ idealCommutator (⊤ : Ideal B) ⊤ :=
      addComm_mem_idealCommutator (Ideal.mem_top x) (Ideal.mem_top y)
    have hzero : x + y - x - y = 0 := Ideal.mem_bot.mp (hbot ▸ hmem)
    have h0 : (s1 * s2 * s1⁻¹ * s2⁻¹) 0 = (1 : Equiv.Perm (Fin 3)) 0 :=
      congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0)
        (Additive.ofMul.injective (congrArg TrivialSkewLeftBrace.toAdd hzero))
    revert h0
    decide
  exact ⟨hR1, hne⟩

/-- **Existential `[Nontrivial]` separation witness ($A \ast A = \bot$ vs. $[A, A]^A \ne \bot$)**:
there exists a nontrivial skew left brace $A$ with `rightPower A 1 = ⊥` and
`idealCommutator ⊤ ⊤ ≠ ⊥`. -/
theorem exists_nontrivial_rightPower_eq_bot_idealCommutator_ne_bot :
    ∃ (A : Type) (_ : SkewLeftBrace A),
      Nontrivial A ∧ rightPower A 1 = ⊥ ∧ idealCommutator (⊤ : Ideal A) ⊤ ≠ ⊥ :=
  ⟨TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3))), inferInstance, inferInstance,
    sym3_rightPower_eq_bot_and_idealCommutator_ne_bot.1,
    sym3_rightPower_eq_bot_and_idealCommutator_ne_bot.2⟩

private structure TriZ2Brace where
  u : ZMod 2
  v : ZMod 2
  t : ZMod 2
  deriving DecidableEq

private def triZ2BraceEquiv : TriZ2Brace ≃ ZMod 2 × ZMod 2 × ZMod 2 where
  toFun x := (x.u, x.v, x.t)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl

private instance : Fintype TriZ2Brace :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2 × ZMod 2) triZ2BraceEquiv.symm

private instance : AddCommGroup TriZ2Brace where
  zero := ⟨0, 0, 0⟩
  add x y := ⟨x.u + y.u, x.v + y.v, x.t + y.t⟩
  neg x := ⟨-x.u, -x.v, -x.t⟩
  nsmul n x := ⟨n • x.u, n • x.v, n • x.t⟩
  zsmul z x := ⟨z • x.u, z • x.v, z • x.t⟩
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  neg_add_cancel := by decide
  add_comm := by decide
  nsmul_zero x := by
    change TriZ2Brace.mk (0 • x.u) (0 • x.v) (0 • x.t) = ⟨0, 0, 0⟩
    simp only [zero_nsmul]
  nsmul_succ n x := by
    change TriZ2Brace.mk ((n + 1) • x.u) ((n + 1) • x.v) ((n + 1) • x.t) =
      ⟨n • x.u + x.u, n • x.v + x.v, n • x.t + x.t⟩
    simp only [add_nsmul, one_nsmul]
  zsmul_zero' x := by
    change TriZ2Brace.mk ((0 : ℤ) • x.u) ((0 : ℤ) • x.v) ((0 : ℤ) • x.t) = ⟨0, 0, 0⟩
    simp only [zero_zsmul]
  zsmul_succ' n x := by
    change TriZ2Brace.mk (((n.succ : ℕ) : ℤ) • x.u) (((n.succ : ℕ) : ℤ) • x.v)
        (((n.succ : ℕ) : ℤ) • x.t) =
      ⟨(n : ℤ) • x.u + x.u, (n : ℤ) • x.v + x.v, (n : ℤ) • x.t + x.t⟩
    simp only [Nat.cast_succ, add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    change TriZ2Brace.mk (Int.negSucc n • x.u) (Int.negSucc n • x.v)
        (Int.negSucc n • x.t) =
      ⟨-(((n.succ : ℕ) : ℤ) • x.u), -(((n.succ : ℕ) : ℤ) • x.v),
        -(((n.succ : ℕ) : ℤ) • x.t)⟩
    simp only [SubNegMonoid.zsmul_neg']

private instance : SkewLeftBrace TriZ2Brace where
  one := ⟨0, 0, 0⟩
  mul x y := ⟨x.u + y.u + x.t * y.v, x.v + y.v, x.t + y.t⟩
  inv x := ⟨x.u + x.t * x.v, x.v, x.t⟩
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  inv_mul_cancel := by decide
  mul_add := by decide

private instance : Nontrivial TriZ2Brace :=
  ⟨⟨⟨0, 1, 0⟩, ⟨0, 0, 0⟩, by decide⟩⟩

private def triZ2RightSubbrace : Subbrace TriZ2Brace where
  carrier := {x : TriZ2Brace | x.u = 0 ∧ x.t = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {x y} hx hy := ⟨by
    change x.u + y.u = 0; rw [hx.1, hy.1, add_zero], by
    change x.t + y.t = 0; rw [hx.2, hy.2, add_zero]⟩
  neg_mem' {x} hx := ⟨by
    change -x.u = 0; rw [hx.1, neg_zero], by
    change -x.t = 0; rw [hx.2, neg_zero]⟩
  mul_mem' {x y} hx hy := ⟨by
    change x.u + y.u + x.t * y.v = 0; simp [hx.1, hy.1, hx.2], by
    change x.t + y.t = 0; rw [hx.2, hy.2, add_zero]⟩
  inv_mem' {x} hx := ⟨by
    change x.u + x.t * x.v = 0; simp [hx.1, hx.2], by
    change x.t = 0; exact hx.2⟩

private def triZ2StrongLeftSubbrace : Subbrace TriZ2Brace where
  carrier := {x : TriZ2Brace | x.u = 0 ∧ x.v = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' {x y} hx hy := ⟨by
    change x.u + y.u = 0; rw [hx.1, hy.1, add_zero], by
    change x.v + y.v = 0; rw [hx.2, hy.2, add_zero]⟩
  neg_mem' {x} hx := ⟨by
    change -x.u = 0; rw [hx.1, neg_zero], by
    change -x.v = 0; rw [hx.2, neg_zero]⟩
  mul_mem' {x y} hx hy := ⟨by
    change x.u + y.u + x.t * y.v = 0; simp [hx.1, hy.1, hy.2], by
    change x.v + y.v = 0; rw [hx.2, hy.2, add_zero]⟩
  inv_mem' {x} hx := ⟨by
    change x.u + x.t * x.v = 0; simp [hx.1, hx.2], by
    change x.v = 0; exact hx.2⟩

/-- **Positive right-ideal separation witness**: in the $8$-element skew left brace on
$(\mathbb{Z}/2\mathbb{Z})^3$ with $(u, v, t) \cdot (u', v', t') = (u + u' + t v', v + v', t + t')$,
the order-$2$ subbrace $\{(0, v, 0)\}$ is proper and nontrivial, and is a right ideal but not a
left ideal. -/
theorem exists_nontrivial_rightIdeal_not_isLeftIdeal :
    ∃ (A : Type) (_ : SkewLeftBrace A) (S : Subbrace A),
      Nontrivial A ∧ S ≠ ⊥ ∧ S ≠ ⊤ ∧ Subbrace.IsRightIdeal S ∧ ¬ S.IsLeftIdeal := by
  refine ⟨TriZ2Brace, inferInstance, triZ2RightSubbrace, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro h
    have hmem : (⟨0, 1, 0⟩ : TriZ2Brace) ∈ triZ2RightSubbrace := ⟨rfl, rfl⟩
    rw [h, Subbrace.mem_bot] at hmem
    have h0 : (1 : ZMod 2) = 0 := congrArg TriZ2Brace.v hmem
    revert h0; decide
  · intro h
    have hmem : (⟨1, 0, 0⟩ : TriZ2Brace) ∈ triZ2RightSubbrace := h ▸ Subbrace.mem_top _
    have h0 : (1 : ZMod 2) = 0 := hmem.1
    revert h0; decide
  · rw [Subbrace.isRightIdeal_iff]
    intro x hx a
    have hlam : ∀ y z : TriZ2Brace, y.t = 0 → star y z = 0 := by decide
    rw [hlam x a hx.2]
    exact triZ2RightSubbrace.zero_mem'
  · intro hleft
    have hmem : lambdaFun (⟨0, 0, 1⟩ : TriZ2Brace) ⟨0, 1, 0⟩ ∈ triZ2RightSubbrace :=
      hleft ⟨0, 0, 1⟩ ⟨0, 1, 0⟩ ⟨rfl, rfl⟩
    have hstar : (lambdaFun (⟨0, 0, 1⟩ : TriZ2Brace) ⟨0, 1, 0⟩).u = 1 := by decide
    have hu : (lambdaFun (⟨0, 0, 1⟩ : TriZ2Brace) ⟨0, 1, 0⟩).u = 0 := hmem.1
    rw [hstar] at hu
    revert hu; decide

/-- **Negative right-ideal separation witness**: in the same $8$-element skew left brace, the
order-$2$ subbrace $\{(0, 0, t)\}$ is proper and nontrivial, and is a strong left ideal but not a
right ideal. -/
theorem exists_nontrivial_strongLeftIdeal_not_isRightIdeal :
    ∃ (A : Type) (_ : SkewLeftBrace A) (S : Subbrace A),
      Nontrivial A ∧ S ≠ ⊥ ∧ S ≠ ⊤ ∧ S.IsStrongLeftIdeal ∧ ¬ Subbrace.IsRightIdeal S := by
  refine ⟨TriZ2Brace, inferInstance, triZ2StrongLeftSubbrace, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro h
    have hmem : (⟨0, 0, 1⟩ : TriZ2Brace) ∈ triZ2StrongLeftSubbrace := ⟨rfl, rfl⟩
    rw [h, Subbrace.mem_bot] at hmem
    have h0 : (1 : ZMod 2) = 0 := congrArg TriZ2Brace.t hmem
    revert h0; decide
  · intro h
    have hmem : (⟨1, 0, 0⟩ : TriZ2Brace) ∈ triZ2StrongLeftSubbrace := h ▸ Subbrace.mem_top _
    have h0 : (1 : ZMod 2) = 0 := hmem.1
    revert h0; decide
  · refine ⟨fun a x hx ↦ ?_, ⟨fun n hn g ↦ ?_⟩⟩
    · have hfix : ∀ b y : TriZ2Brace, y.u = 0 → y.v = 0 →
          (lambdaFun b y).u = 0 ∧ (lambdaFun b y).v = 0 := by decide
      exact hfix a x hx.1 hx.2
    · change (g + n + -g).u = 0 ∧ (g + n + -g).v = 0
      rw [add_assoc, add_comm n (-g), ← add_assoc, add_neg_cancel, zero_add]
      exact hn
  · rw [Subbrace.isRightIdeal_iff]
    intro hright
    have hmem := hright ⟨0, 0, 1⟩ ⟨rfl, rfl⟩ ⟨0, 1, 0⟩
    have hstar : (star (⟨0, 0, 1⟩ : TriZ2Brace) ⟨0, 1, 0⟩).u = 1 := by decide
    have hu : (star (⟨0, 0, 1⟩ : TriZ2Brace) ⟨0, 1, 0⟩).u = 0 := hmem.1
    rw [hstar] at hu
    revert hu; decide

end SkewLeftBrace

end Witnesses
