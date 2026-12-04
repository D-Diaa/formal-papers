module

public import PaperLib.Algebra.Ring.GammaRing.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Virtual Peirce Complements and Peirce Decompositions in $\Gamma$-Rings

Peirce decomposition theory for $\gamma_0$-idempotents in Barnes $\Gamma$-rings that need not
possess a $\gamma_0$-unity:

1. **Virtual Peirce complements (`PaperLib.GammaRing.PeirceComplement`)**: a pair of additive
   operators $e_2 : \Gamma \to M \to M$ and $e_2' : M \to \Gamma \to M$ modeling left and right
   multiplication by a virtual complement $1 - e_1$ via
   $e_2(\gamma_0, a) = a - e_1\gamma_0 a$, $e_2'(a, \gamma_0) = a - a\gamma_0 e_1$, and
   $e_2'(a, \alpha)\beta b = a\alpha e_2(\beta, b)$, together with the virtual $\gamma_0$-unity
   operations `gmulVirtualOneLeft` and `gmulVirtualOneRight`.
2. **Orthogonality, Peirce projections, and four-summand direct sum
   (`PaperLib.GammaRing.PeirceComplement.proj`, `PaperLib.GammaRing.PeirceComplement.summand`,
   `PaperLib.GammaRing.PeirceComplement.peirce_decomp`,
   `PaperLib.GammaRing.PeirceComplement.gmul_mem_summand`,
   `PaperLib.GammaRing.PeirceComplement.gmul_gamma_eq_zero_of_ne`)**: idempotence and pairwise
   orthogonality of the four Peirce projections $P_{ij}$ ($i, j \in \mathrm{Fin}\;2$), four-part
   direct-sum decomposition $M = M_{00} \oplus M_{01} \oplus M_{10} \oplus M_{11}$,
   multiplicative grading $M_{ij}\Gamma M_{kl} \subseteq M_{il}$, and $\gamma_0$-orthogonality
   $M_{ij}\gamma_0 M_{kl} = \{0\}$ for $j \neq k$.
3. **Automatic outer associativity and $\Gamma$-additivity
   (`PaperLib.GammaRing.PeirceComplement.gmul_e₂'_assoc_of_right_nondeg`,
   `PaperLib.GammaRing.PeirceComplement.e₂_gmul_assoc_of_left_nondeg`)**: outer associativity and
   additivity in the $\Gamma$-argument derived from right or left faithfulness of multiplication.
4. **Canonical unital realization, prime-ring conditions, and non-unital separation
   (`PaperLib.GammaRing.PeirceComplement.ofIsGammaUnity`,
   `PaperLib.GammaRing.PeirceComplement.primeUnital_conditions`,
   `PaperLib.GammaRing.EvenOffDiagMat2Z`, `PaperLib.GammaRing.evenOffDiagPeirceComplement`)**:
   realization $e_2(\alpha, a) = (u - e_1)\alpha a$ when a $\gamma_0$-unity $u$ exists, prime-ring
   nondegeneracy consequences, and an explicit non-unital $2 \times 2$ integer matrix $\Gamma$-ring
   admitting no $\gamma$-unity yet possessing a nontrivial $1$-idempotent with a genuine virtual
   Peirce complement.

## Main definitions

- `PaperLib.GammaRing.PeirceComplement`: virtual Peirce complement of an element $e_1 \in M$ at
  $\gamma_0 \in \Gamma$.
- `PaperLib.GammaRing.PeirceComplement.gmulVirtualOneLeft`,
  `PaperLib.GammaRing.PeirceComplement.gmulVirtualOneRight`: virtual unity actions
  $\alpha \cdot a \mapsto e_1\alpha a + e_2(\alpha, a)$ and
  $a \cdot \alpha \mapsto a\alpha e_1 + e_2'(a, \alpha)$.
- `PaperLib.GammaRing.PeirceComplement.proj`, `PaperLib.GammaRing.PeirceComplement.summand`: the
  four Peirce projections $M \to_+ M$ and Peirce summands `AddSubgroup M` indexed by
  `Fin 2 × Fin 2`.
- `PaperLib.GammaRing.PeirceComplement.ofIsGammaUnity`: canonical virtual Peirce complement
  induced by a $\gamma_0$-unity.
- `PaperLib.GammaRing.EvenOffDiagMat2Z`, `PaperLib.GammaRing.evenOffDiagE00`,
  `PaperLib.GammaRing.evenOffDiagPeirceComplement`: non-unital $2 \times 2$ integer matrix subring
  separation witness.

## Main results

- `PaperLib.GammaRing.PeirceComplement.proj_proj`,
  `PaperLib.GammaRing.PeirceComplement.peirce_decomp`,
  `PaperLib.GammaRing.PeirceComplement.peirce_decomp_unique`,
  `PaperLib.GammaRing.PeirceComplement.gmul_mem_summand`,
  `PaperLib.GammaRing.PeirceComplement.gmul_gamma_eq_zero_of_ne`: four-summand direct sum
  decomposition, multiplicative grading, and $\gamma_0$-orthogonality.
- `PaperLib.GammaRing.PeirceComplement.gmul_e₂'_assoc_of_right_nondeg`,
  `PaperLib.GammaRing.PeirceComplement.e₂_gmul_assoc_of_left_nondeg`: outer associativity and
  $\Gamma$-additivity under nondegeneracy.
- `PaperLib.GammaRing.PeirceComplement.primeUnital_conditions`: annihilator and corner
  nondegeneracy properties in prime $\Gamma$-rings with a $\gamma_0$-unity and nontrivial
  $\gamma_0$-idempotent.
- `PaperLib.GammaRing.not_isGammaUnity_evenOffDiagMat2Z`,
  `PaperLib.GammaRing.isNontrivialGammaIdempotent_evenOffDiagE00`: separation of virtual Peirce
  complements from $\gamma$-unities.

## References

- W. E. Barnes, *On the $\Gamma$-rings of Nobusawa*, Pacific J. Math. **18** (1966), 411–422,
  DOI `10.2140/pjm.1966.18.411`.
- J. Luh, *On the theory of simple $\Gamma$-rings*, Michigan Math. J. **16** (1969), 65–75,
  DOI `10.1307/mmj/1029000167`.
- S. Kyuno, *On prime gamma rings*, Pacific J. Math. **75** (1978), 185–190,
  DOI `10.2140/pjm.1978.75.185`.
- T. Y. Lam, *Lectures on Modules and Rings*, Springer (1999), DOI `10.1007/978-1-4612-0525-8`.
- N. Jacobson, *Structure of Rings*, AMS Colloquium Publications **37** (1956),
  DOI `10.1090/coll/037`.
-/

public section

universe u v

namespace PaperLib

namespace GammaRing

/-! ### 1. Virtual Peirce complements and virtual unity operations -/

/-- A virtual Peirce complement of $e_1 \in M$ at $\gamma_0 \in \Gamma$ in a Barnes $\Gamma$-ring
$(M, \Gamma)$ consists of operators $e_2 : \Gamma \to M \to M$ and $e_2' : M \to \Gamma \to M$
additive in their $M$-arguments, satisfying $e_2(\gamma_0, a) = a - e_1\gamma_0 a$,
$e_2'(a, \gamma_0) = a - a\gamma_0 e_1$, and middle associativity
$e_2'(a, \alpha)\beta b = a\alpha e_2(\beta, b)$. -/
@[ext]
structure PeirceComplement (M : Type u) (Γ : Type v) [AddCommGroup M] [AddCommGroup Γ]
    [GammaRing M Γ] (γ₀ : Γ) (e₁ : M) where
  /-- Left virtual complement multiplication $e_2(\alpha, a)$ modeling $(1 - e_1)\alpha a$. -/
  e₂ : Γ → M → M
  /-- Right virtual complement multiplication $e_2'(a, \alpha)$ modeling $a\alpha(1 - e_1)$. -/
  e₂' : M → Γ → M
  /-- Right additivity of $e_2$ in its $M$-argument. -/
  e₂_add_right (α : Γ) (a b : M) : e₂ α (a + b) = e₂ α a + e₂ α b
  /-- Left additivity of $e_2'$ in its $M$-argument. -/
  e₂'_add_left (a b : M) (α : Γ) : e₂' (a + b) α = e₂' a α + e₂' b α
  /-- Action of $e_2$ at $\gamma_0$: $e_2(\gamma_0, a) = a - e_1\gamma_0 a$. -/
  e₂_spec (a : M) : e₂ γ₀ a = a - gmul e₁ γ₀ a
  /-- Action of $e_2'$ at $\gamma_0$: $e_2'(a, \gamma_0) = a - a\gamma_0 e_1$. -/
  e₂'_spec (a : M) : e₂' a γ₀ = a - gmul a γ₀ e₁
  /-- Middle associativity: $e_2'(a, \alpha)\beta b = a\alpha e_2(\beta, b)$. -/
  gmul_e₂_assoc (a b : M) (α β : Γ) : gmul (e₂' a α) β b = gmul a α (e₂ β b)

namespace PeirceComplement

section VirtualUnity

variable {M : Type u} {Γ : Type v} [AddCommGroup M] [AddCommGroup Γ] [GammaRing M Γ]
variable {γ₀ : Γ} {e₁ : M} (pc : PeirceComplement M Γ γ₀ e₁)

/-- Zero absorption in the $M$-argument of `PeirceComplement.e₂`. -/
@[simp, grind =] theorem e₂_zero_right (α : Γ) : pc.e₂ α 0 = 0 := by
  have h := pc.e₂_add_right α 0 0; rw [zero_add] at h; exact left_eq_add.mp h

/-- Zero absorption in the $M$-argument of `PeirceComplement.e₂'`. -/
@[simp, grind =] theorem e₂'_zero_left (α : Γ) : pc.e₂' 0 α = 0 := by
  have h := pc.e₂'_add_left 0 0 α; rw [zero_add] at h; exact left_eq_add.mp h

/-- Negation in the $M$-argument of `PeirceComplement.e₂`. -/
@[simp, grind =] theorem e₂_neg_right (α : Γ) (a : M) : pc.e₂ α (-a) = -pc.e₂ α a := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← pc.e₂_add_right, neg_add_cancel, pc.e₂_zero_right]

/-- Negation in the $M$-argument of `PeirceComplement.e₂'`. -/
@[simp, grind =] theorem e₂'_neg_left (a : M) (α : Γ) : pc.e₂' (-a) α = -pc.e₂' a α := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← pc.e₂'_add_left, neg_add_cancel, pc.e₂'_zero_left]

/-- Subtraction in the $M$-argument of `PeirceComplement.e₂`. -/
@[simp, grind =] theorem e₂_sub_right (α : Γ) (a b : M) :
    pc.e₂ α (a - b) = pc.e₂ α a - pc.e₂ α b := by
  rw [sub_eq_add_neg, pc.e₂_add_right, pc.e₂_neg_right, ← sub_eq_add_neg]

/-- Subtraction in the $M$-argument of `PeirceComplement.e₂'`. -/
@[simp, grind =] theorem e₂'_sub_left (a b : M) (α : Γ) :
    pc.e₂' (a - b) α = pc.e₂' a α - pc.e₂' b α := by
  rw [sub_eq_add_neg, pc.e₂'_add_left, pc.e₂'_neg_left, ← sub_eq_add_neg]

/-- Left virtual complement action `pc.e₂ α` bundled as an additive endomorphism $M \to_+ M$. -/
def e₂AddHom (α : Γ) : M →+ M where
  toFun a := pc.e₂ α a
  map_zero' := pc.e₂_zero_right α
  map_add' a b := pc.e₂_add_right α a b

/-- Unfolding of `PeirceComplement.e₂AddHom`. -/
theorem e₂AddHom_def (α : Γ) :
    pc.e₂AddHom α =
      { toFun := fun a ↦ pc.e₂ α a, map_zero' := pc.e₂_zero_right α,
        map_add' := fun a b ↦ pc.e₂_add_right α a b } := by rfl

/-- Evaluation of `PeirceComplement.e₂AddHom`. -/
@[simp, grind =] theorem e₂AddHom_apply (α : Γ) (a : M) :
    pc.e₂AddHom α a = pc.e₂ α a := by rfl

/-- Right virtual complement action `fun a ↦ pc.e₂' a α` bundled as $M \to_+ M$. -/
def e₂'AddHom (α : Γ) : M →+ M where
  toFun a := pc.e₂' a α
  map_zero' := pc.e₂'_zero_left α
  map_add' a b := pc.e₂'_add_left a b α

/-- Unfolding of `PeirceComplement.e₂'AddHom`. -/
theorem e₂'AddHom_def (α : Γ) :
    pc.e₂'AddHom α =
      { toFun := fun a ↦ pc.e₂' a α, map_zero' := pc.e₂'_zero_left α,
        map_add' := fun a b ↦ pc.e₂'_add_left a b α } := by rfl

/-- Evaluation of `PeirceComplement.e₂'AddHom`. -/
@[simp, grind =] theorem e₂'AddHom_apply (α : Γ) (a : M) :
    pc.e₂'AddHom α a = pc.e₂' a α := by rfl

/-- Left virtual unity multiplication $(\alpha, a) \mapsto e_1\alpha a + e_2(\alpha, a)$. -/
def gmulVirtualOneLeft (α : Γ) (a : M) : M :=
  gmul e₁ α a + pc.e₂ α a

/-- Definitional unfolding of `PeirceComplement.gmulVirtualOneLeft`. -/
theorem gmulVirtualOneLeft_def (α : Γ) (a : M) :
    pc.gmulVirtualOneLeft α a = gmul e₁ α a + pc.e₂ α a := by rfl

/-- Right virtual unity multiplication $(a, \alpha) \mapsto a\alpha e_1 + e_2'(a, \alpha)$. -/
def gmulVirtualOneRight (a : M) (α : Γ) : M :=
  gmul a α e₁ + pc.e₂' a α

/-- Definitional unfolding of `PeirceComplement.gmulVirtualOneRight`. -/
theorem gmulVirtualOneRight_def (a : M) (α : Γ) :
    pc.gmulVirtualOneRight a α = gmul a α e₁ + pc.e₂' a α := by rfl

/-- Left virtual $\gamma_0$-unity identity: $e_1\gamma_0 a + e_2(\gamma_0, a) = a$. -/
@[simp, grind =] theorem gmulVirtualOneLeft_self (a : M) : pc.gmulVirtualOneLeft γ₀ a = a := by
  rw [gmulVirtualOneLeft_def, pc.e₂_spec, add_sub_cancel]

/-- Right virtual $\gamma_0$-unity identity: $a\gamma_0 e_1 + e_2'(a, \gamma_0) = a$. -/
@[simp, grind =] theorem gmulVirtualOneRight_self (a : M) : pc.gmulVirtualOneRight a γ₀ = a := by
  rw [gmulVirtualOneRight_def, pc.e₂'_spec, add_sub_cancel]

/-- Middle associativity between right and left virtual unity multiplications:
$(a\alpha e_1 + e_2'(a, \alpha))\beta b = a\alpha(e_1\beta b + e_2(\beta, b))$. -/
theorem gmul_virtualOne_assoc (a b : M) (α β : Γ) :
    gmul (pc.gmulVirtualOneRight a α) β b = gmul a α (pc.gmulVirtualOneLeft β b) := by
  rw [gmulVirtualOneRight_def, gmulVirtualOneLeft_def, gmul_add_left, gmul_add_right, gmul_assoc,
    pc.gmul_e₂_assoc]

end VirtualUnity

/-! ### 2. Orthogonality, Peirce projections, and four-summand direct sum -/

section PeirceDecomposition

variable {M : Type u} {Γ : Type v} [AddCommGroup M] [AddCommGroup Γ] [GammaRing M Γ]
variable {γ₀ : Γ} {e₁ : M} (pc : PeirceComplement M Γ γ₀ e₁)

/-- Left $\gamma_0$-orthogonality of $e_1$ and $e_2$: $e_1\gamma_0 e_2(\beta, b) = 0$. -/
theorem gmul_e₁_e₂ (he₁ : IsGammaIdempotent γ₀ e₁) (β : Γ) (b : M) :
    gmul e₁ γ₀ (pc.e₂ β b) = 0 := by
  have h1 : gmul e₁ γ₀ (pc.gmulVirtualOneLeft β b) = gmul e₁ β b := by
    rw [← pc.gmul_virtualOne_assoc, pc.gmulVirtualOneRight_self]
  rw [gmulVirtualOneLeft_def, gmul_add_right, ← gmul_assoc, he₁.gmul_self] at h1
  exact left_eq_add.mp h1.symm

/-- Right $\gamma_0$-orthogonality of $e_2'$ and $e_1$: $e_2'(a, \beta)\gamma_0 e_1 = 0$. -/
theorem gmul_e₂'_e₁ (he₁ : IsGammaIdempotent γ₀ e₁) (a : M) (β : Γ) :
    gmul (pc.e₂' a β) γ₀ e₁ = 0 := by
  have h1 : gmul (pc.gmulVirtualOneRight a β) γ₀ e₁ = gmul a β e₁ := by
    rw [pc.gmul_virtualOne_assoc, pc.gmulVirtualOneLeft_self]
  rw [gmulVirtualOneRight_def, gmul_add_left, gmul_assoc, he₁.gmul_self] at h1
  exact left_eq_add.mp h1.symm

/-- Annihilation of $e_1\beta b$ by $e_2(\gamma_0, -)$: $e_2(\gamma_0, e_1\beta b) = 0$. -/
theorem e₂_gmul_e₁ (he₁ : IsGammaIdempotent γ₀ e₁) (β : Γ) (b : M) :
    pc.e₂ γ₀ (gmul e₁ β b) = 0 := by
  rw [pc.e₂_spec, ← gmul_assoc, he₁.gmul_self, sub_self]

/-- Annihilation of $a\beta e_1$ by $e_2'(-, \gamma_0)$: $e_2'(a\beta e_1, \gamma_0) = 0$. -/
theorem e₂'_gmul_e₁ (he₁ : IsGammaIdempotent γ₀ e₁) (a : M) (β : Γ) :
    pc.e₂' (gmul a β e₁) γ₀ = 0 := by
  rw [pc.e₂'_spec, gmul_assoc, he₁.gmul_self, sub_self]

/-- Left idempotence of $e_2(\gamma_0, -)$ on images of $e_2$:
$e_2(\gamma_0, e_2(\beta, b)) = e_2(\beta, b)$. -/
theorem e₂_gmul_e₂ (he₁ : IsGammaIdempotent γ₀ e₁) (β : Γ) (b : M) :
    pc.e₂ γ₀ (pc.e₂ β b) = pc.e₂ β b := by
  rw [pc.e₂_spec, pc.gmul_e₁_e₂ he₁, sub_zero]

/-- Right idempotence of $e_2'(-, \gamma_0)$ on images of $e_2'$:
$e_2'(e_2'(a, \beta), \gamma_0) = e_2'(a, \beta)$. -/
theorem e₂'_gmul_e₂' (he₁ : IsGammaIdempotent γ₀ e₁) (a : M) (β : Γ) :
    pc.e₂' (pc.e₂' a β) γ₀ = pc.e₂' a β := by
  rw [pc.e₂'_spec, pc.gmul_e₂'_e₁ he₁, sub_zero]

/-- Commutation of left and right virtual complement projections at $\gamma_0$:
$e_2(\gamma_0, e_2'(x, \gamma_0)) = e_2'(e_2(\gamma_0, x), \gamma_0)$. -/
theorem e₂_gmul_e₂'_comm (x : M) :
    pc.e₂ γ₀ (pc.e₂' x γ₀) = pc.e₂' (pc.e₂ γ₀ x) γ₀ := by
  rw [pc.e₂'_spec, pc.e₂_sub_right, pc.e₂_spec, pc.e₂_spec, pc.e₂'_sub_left,
    pc.e₂'_spec, pc.e₂'_spec, gmul_assoc]
  abel

/-- The four Peirce projections $P_{ij} : M \to_+ M$ ($i, j \in \mathrm{Fin}\;2$) associated with
a virtual Peirce complement `(e₂, e₂')`:
- $P_{00}(x) = (e_1\gamma_0 x)\gamma_0 e_1$,
- $P_{01}(x) = e_2'(e_1\gamma_0 x, \gamma_0)$,
- $P_{10}(x) = e_2(\gamma_0, x\gamma_0 e_1)$,
- $P_{11}(x) = e_2(\gamma_0, e_2'(x, \gamma_0))$. -/
def proj : Fin 2 → Fin 2 → M →+ M
  | ⟨0, _⟩, ⟨0, _⟩ =>
      (((gmulAddHom (M := M) (Γ := Γ)).flip γ₀).flip e₁).comp
        ((gmulAddHom (M := M) (Γ := Γ) e₁) γ₀)
  | ⟨0, _⟩, ⟨1, _⟩ =>
      (pc.e₂'AddHom γ₀).comp ((gmulAddHom (M := M) (Γ := Γ) e₁) γ₀)
  | ⟨1, _⟩, ⟨0, _⟩ =>
      (pc.e₂AddHom γ₀).comp (((gmulAddHom (M := M) (Γ := Γ)).flip γ₀).flip e₁)
  | ⟨1, _⟩, ⟨1, _⟩ =>
      (pc.e₂AddHom γ₀).comp (pc.e₂'AddHom γ₀)

/-- Unfolding of `PeirceComplement.proj` at `(0, 0)`. -/
@[simp, grind =] theorem proj_zero_zero_apply (x : M) :
    pc.proj 0 0 x = gmul (gmul e₁ γ₀ x) γ₀ e₁ := by
  simp [proj]

/-- Unfolding of `PeirceComplement.proj` at `(0, 1)`. -/
@[simp, grind =] theorem proj_zero_one_apply (x : M) :
    pc.proj 0 1 x = pc.e₂' (gmul e₁ γ₀ x) γ₀ := by
  simp [proj]

/-- Alternative left-outer form of `PeirceComplement.proj 0 1`. -/
theorem proj_zero_one_eq_gmul_e₂' (x : M) :
    pc.proj 0 1 x = gmul e₁ γ₀ (pc.e₂' x γ₀) := by
  rw [proj_zero_one_apply, pc.e₂'_spec, pc.e₂'_spec, gmul_sub_right, gmul_assoc]

/-- Unfolding of `PeirceComplement.proj` at `(1, 0)`. -/
@[simp, grind =] theorem proj_one_zero_apply (x : M) :
    pc.proj 1 0 x = pc.e₂ γ₀ (gmul x γ₀ e₁) := by
  simp [proj]

/-- Alternative right-outer form of `PeirceComplement.proj 1 0`. -/
theorem proj_one_zero_eq_e₂_gmul (x : M) :
    pc.proj 1 0 x = gmul (pc.e₂ γ₀ x) γ₀ e₁ := by
  rw [proj_one_zero_apply, pc.e₂_spec, pc.e₂_spec, sub_gmul, gmul_assoc]

/-- Unfolding of `PeirceComplement.proj` at `(1, 1)`. -/
@[simp, grind =] theorem proj_one_one_apply (x : M) :
    pc.proj 1 1 x = pc.e₂ γ₀ (pc.e₂' x γ₀) := by rfl

private def leftOp : Fin 2 → M →+ M
  | ⟨0, _⟩ => (gmulAddHom (M := M) (Γ := Γ) e₁) γ₀
  | ⟨1, _⟩ => pc.e₂AddHom γ₀

private def rightOp : Fin 2 → M →+ M
  | ⟨0, _⟩ => ((gmulAddHom (M := M) (Γ := Γ)).flip γ₀).flip e₁
  | ⟨1, _⟩ => pc.e₂'AddHom γ₀

private lemma proj_eq_comp (i j : Fin 2) (x : M) :
    pc.proj i j x = pc.leftOp i (pc.rightOp j x) := by
  fin_cases i <;> fin_cases j <;>
    simp only [leftOp, rightOp, gmulAddHom_apply, AddMonoidHom.flip_apply, e₂AddHom_apply,
      e₂'AddHom_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · rw [proj_zero_zero_apply, gmul_assoc]
  · exact pc.proj_zero_one_eq_gmul_e₂' x
  · exact pc.proj_one_zero_apply x
  · exact pc.proj_one_one_apply x

private lemma leftOp_rightOp_comm (i j : Fin 2) (x : M) :
    pc.leftOp i (pc.rightOp j x) = pc.rightOp j (pc.leftOp i x) := by
  fin_cases i <;> fin_cases j <;>
    simp only [leftOp, rightOp, gmulAddHom_apply, AddMonoidHom.flip_apply, e₂AddHom_apply,
      e₂'AddHom_apply]
  · exact (gmul_assoc e₁ x e₁ γ₀ γ₀).symm
  · rw [← pc.proj_zero_one_apply]; exact (pc.proj_zero_one_eq_gmul_e₂' x).symm
  · rw [← pc.proj_one_zero_apply]; exact pc.proj_one_zero_eq_e₂_gmul x
  · exact pc.e₂_gmul_e₂'_comm x

private lemma leftOp_leftOp (he₁ : IsGammaIdempotent γ₀ e₁) (i k : Fin 2) (x : M) :
    pc.leftOp i (pc.leftOp k x) = if i = k then pc.leftOp i x else 0 := by
  fin_cases i <;> fin_cases k <;>
    simp only [leftOp, gmulAddHom_apply, e₂AddHom_apply, ↓reduceIte, Fin.zero_eta, Fin.mk_one,
      Fin.isValue]
  · rw [← gmul_assoc, he₁.gmul_self]
  · exact pc.gmul_e₁_e₂ he₁ γ₀ x
  · exact pc.e₂_gmul_e₁ he₁ γ₀ x
  · exact pc.e₂_gmul_e₂ he₁ γ₀ x

private lemma rightOp_rightOp (he₁ : IsGammaIdempotent γ₀ e₁) (j l : Fin 2) (x : M) :
    pc.rightOp j (pc.rightOp l x) = if j = l then pc.rightOp j x else 0 := by
  fin_cases j <;> fin_cases l <;>
    simp only [rightOp, gmulAddHom_apply, AddMonoidHom.flip_apply, e₂'AddHom_apply, ↓reduceIte,
      Fin.zero_eta, Fin.mk_one, Fin.isValue]
  · rw [gmul_assoc, he₁.gmul_self]
  · exact pc.gmul_e₂'_e₁ he₁ x γ₀
  · exact pc.e₂'_gmul_e₁ he₁ x γ₀
  · exact pc.e₂'_gmul_e₂' he₁ x γ₀

/-- Idempotence and pairwise orthogonality of the Peirce projections:
$P_{ij}(P_{kl}(x)) = P_{ij}(x)$ if $(i, j) = (k, l)$, and $0$ otherwise. -/
theorem proj_proj (he₁ : IsGammaIdempotent γ₀ e₁) (i j k l : Fin 2) (x : M) :
    pc.proj i j (pc.proj k l x) = if i = k ∧ j = l then pc.proj i j x else 0 := by
  rw [pc.proj_eq_comp i j, pc.proj_eq_comp k l,
    ← pc.leftOp_rightOp_comm k j (pc.rightOp l x), pc.rightOp_rightOp he₁]
  split_ifs with hjl hik hik
  · rcases hik with ⟨rfl, _⟩
    rw [pc.leftOp_leftOp he₁, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ← pc.proj_eq_comp]
  · rw [pc.leftOp_leftOp he₁, ite_eq_right_iff.mpr fun h ↦ absurd ⟨h, hjl⟩ hik]
  · exact absurd hik.2 hjl
  · rw [map_zero, map_zero]

/-- Four-summand Peirce decomposition of every element $x \in M$:
$P_{00}(x) + P_{01}(x) + P_{10}(x) + P_{11}(x) = x$. -/
theorem peirce_decomp (x : M) :
    pc.proj 0 0 x + pc.proj 0 1 x + pc.proj 1 0 x + pc.proj 1 1 x = x := by
  have h0 : pc.proj 0 0 x + pc.proj 0 1 x = gmul e₁ γ₀ x := by
    rw [proj_zero_zero_apply, proj_zero_one_apply]
    exact pc.gmulVirtualOneRight_self (gmul e₁ γ₀ x)
  have h1 : pc.proj 1 0 x + pc.proj 1 1 x = pc.e₂ γ₀ x := by
    rw [proj_one_zero_apply, proj_one_one_apply, ← pc.e₂_add_right]
    exact congrArg (pc.e₂ γ₀) (pc.gmulVirtualOneRight_self x)
  calc
    pc.proj 0 0 x + pc.proj 0 1 x + pc.proj 1 0 x + pc.proj 1 1 x
      = (pc.proj 0 0 x + pc.proj 0 1 x) + (pc.proj 1 0 x + pc.proj 1 1 x) := by abel
    _ = gmul e₁ γ₀ x + pc.e₂ γ₀ x := by rw [h0, h1]
    _ = x := pc.gmulVirtualOneLeft_self x

/-- The $(i, j)$-Peirce summand $M_{ij} := \mathrm{range}(P_{ij}) \le M$ as an additive
subgroup of $M$. -/
def summand (i j : Fin 2) : AddSubgroup M :=
  (pc.proj i j).range

/-- Definitional unfolding of `PeirceComplement.summand`. -/
theorem summand_def (i j : Fin 2) : pc.summand i j = (pc.proj i j).range := by rfl

/-- Every projected element $P_{ij}(x)$ lies in the $(i, j)$-Peirce summand. -/
theorem proj_mem_summand (i j : Fin 2) (x : M) : pc.proj i j x ∈ pc.summand i j :=
  AddMonoidHom.mem_range.mpr ⟨x, rfl⟩

/-- Any element $x \in M_{ij}$ is fixed by the projection $P_{ij}$. -/
theorem eq_proj_of_mem_summand (he₁ : IsGammaIdempotent γ₀ e₁) {i j : Fin 2} {x : M}
    (hx : x ∈ pc.summand i j) : pc.proj i j x = x := by
  obtain ⟨z, rfl⟩ := AddMonoidHom.mem_range.mp hx
  have h := pc.proj_proj he₁ i j i j z
  simpa only [and_self, ↓reduceIte] using h

/-- Membership characterization for Peirce summands: $x \in M_{ij} \iff P_{ij}(x) = x$. -/
theorem mem_summand_iff (he₁ : IsGammaIdempotent γ₀ e₁) {i j : Fin 2} {x : M} :
    x ∈ pc.summand i j ↔ pc.proj i j x = x :=
  ⟨pc.eq_proj_of_mem_summand he₁, fun h ↦ h ▸ pc.proj_mem_summand i j x⟩

/-- Uniqueness of the four-summand Peirce decomposition: if
$x = x_{00} + x_{01} + x_{10} + x_{11}$ with $x_{ij} \in M_{ij}$, then $x_{ij} = P_{ij}(x)$ for
all $i, j \in \mathrm{Fin}\;2$. -/
theorem peirce_decomp_unique (he₁ : IsGammaIdempotent γ₀ e₁) {x x₀₀ x₀₁ x₁₀ x₁₁ : M}
    (h₀₀ : x₀₀ ∈ pc.summand 0 0) (h₀₁ : x₀₁ ∈ pc.summand 0 1)
    (h₁₀ : x₁₀ ∈ pc.summand 1 0) (h₁₁ : x₁₁ ∈ pc.summand 1 1)
    (hsum : x₀₀ + x₀₁ + x₁₀ + x₁₁ = x) :
    x₀₀ = pc.proj 0 0 x ∧ x₀₁ = pc.proj 0 1 x ∧
      x₁₀ = pc.proj 1 0 x ∧ x₁₁ = pc.proj 1 1 x := by
  have happly (i j : Fin 2) :
      pc.proj i j x₀₀ + pc.proj i j x₀₁ + pc.proj i j x₁₀ + pc.proj i j x₁₁ = pc.proj i j x := by
    rw [← map_add, ← map_add, ← map_add, hsum]
  have h00' := happly 0 0
  have h01' := happly 0 1
  have h10' := happly 1 0
  have h11' := happly 1 1
  obtain ⟨z₀₀, rfl⟩ := AddMonoidHom.mem_range.mp h₀₀
  obtain ⟨z₀₁, rfl⟩ := AddMonoidHom.mem_range.mp h₀₁
  obtain ⟨z₁₀, rfl⟩ := AddMonoidHom.mem_range.mp h₁₀
  obtain ⟨z₁₁, rfl⟩ := AddMonoidHom.mem_range.mp h₁₁
  simp only [pc.proj_proj he₁] at h00' h01' h10' h11'
  simp only [and_self, ↓reduceIte, Fin.isValue, Fin.reduceEq, and_false,
    false_and, add_zero, zero_add] at h00' h01' h10' h11'
  exact ⟨h00', h01', h10', h11'⟩

private lemma leftOp_eq_of_mem_summand (he₁ : IsGammaIdempotent γ₀ e₁) {i j : Fin 2} {x : M}
    (hx : x ∈ pc.summand i j) : pc.leftOp i x = x := by
  have hfix : pc.leftOp i (pc.rightOp j x) = x := by
    rw [← pc.proj_eq_comp]; exact pc.eq_proj_of_mem_summand he₁ hx
  calc
    pc.leftOp i x = pc.leftOp i (pc.leftOp i (pc.rightOp j x)) := by rw [hfix]
    _ = pc.leftOp i (pc.rightOp j x) := by
      have h := pc.leftOp_leftOp he₁ i i (pc.rightOp j x)
      simpa only [↓reduceIte] using h
    _ = x := hfix

private lemma rightOp_eq_of_mem_summand (he₁ : IsGammaIdempotent γ₀ e₁) {i j : Fin 2} {x : M}
    (hx : x ∈ pc.summand i j) : pc.rightOp j x = x := by
  have hfix : pc.rightOp j (pc.leftOp i x) = x := by
    rw [← pc.leftOp_rightOp_comm, ← pc.proj_eq_comp]; exact pc.eq_proj_of_mem_summand he₁ hx
  calc
    pc.rightOp j x = pc.rightOp j (pc.rightOp j (pc.leftOp i x)) := by rw [hfix]
    _ = pc.rightOp j (pc.leftOp i x) := by
      have h := pc.rightOp_rightOp he₁ j j (pc.leftOp i x)
      simpa only [↓reduceIte] using h
    _ = x := hfix

/-- Multiplicative grading of the Peirce decomposition: for every $\alpha \in \Gamma$,
$M_{ij}\alpha M_{kl} \subseteq M_{il}$. -/
theorem gmul_mem_summand (he₁ : IsGammaIdempotent γ₀ e₁) {i j k l : Fin 2} {x y : M}
    (hx : x ∈ pc.summand i j) (hy : y ∈ pc.summand k l) (α : Γ) :
    gmul x α y ∈ pc.summand i l := by
  rw [pc.mem_summand_iff he₁, pc.proj_eq_comp]
  have hleft : pc.leftOp i (gmul x α y) = gmul x α y := by
    have hxi := pc.leftOp_eq_of_mem_summand he₁ hx
    fin_cases i
    · simp only [leftOp, gmulAddHom_apply] at hxi ⊢
      rw [← gmul_assoc, hxi]
    · simp only [leftOp, e₂AddHom_apply] at hxi ⊢
      have he1x : gmul e₁ γ₀ x = 0 := by
        have hs := pc.e₂_spec x; rw [hxi] at hs; exact sub_eq_self.mp hs.symm
      rw [pc.e₂_spec, ← gmul_assoc, he1x, zero_gmul, sub_zero]
  have hright : pc.rightOp l (gmul x α y) = gmul x α y := by
    have hyl := pc.rightOp_eq_of_mem_summand he₁ hy
    fin_cases l
    · simp only [rightOp, gmulAddHom_apply, AddMonoidHom.flip_apply] at hyl ⊢
      rw [gmul_assoc, hyl]
    · simp only [rightOp, e₂'AddHom_apply] at hyl ⊢
      have hye1 : gmul y γ₀ e₁ = 0 := by
        have hs := pc.e₂'_spec y; rw [hyl] at hs; exact sub_eq_self.mp hs.symm
      rw [pc.e₂'_spec, gmul_assoc, hye1, gmul_zero_right, sub_zero]
  rw [hright, hleft]

/-- $\gamma_0$-orthogonality of incompatible Peirce summands: if $j \neq k$, then
$M_{ij}\gamma_0 M_{kl} = \{0\}$. -/
theorem gmul_gamma_eq_zero_of_ne (he₁ : IsGammaIdempotent γ₀ e₁) {i j k l : Fin 2}
    (hjk : j ≠ k) {x y : M} (hx : x ∈ pc.summand i j) (hy : y ∈ pc.summand k l) :
    gmul x γ₀ y = 0 := by
  have hxj := pc.rightOp_eq_of_mem_summand he₁ hx
  have hyk := pc.leftOp_eq_of_mem_summand he₁ hy
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · simp only [rightOp, gmulAddHom_apply, AddMonoidHom.flip_apply] at hxj
    simp only [leftOp, e₂AddHom_apply] at hyk
    rw [← hxj, ← hyk, gmul_assoc, pc.gmul_e₁_e₂ he₁, gmul_zero_right]
  · simp only [rightOp, e₂'AddHom_apply] at hxj
    simp only [leftOp, gmulAddHom_apply] at hyk
    rw [← hxj, ← hyk, ← gmul_assoc, pc.gmul_e₂'_e₁ he₁, zero_gmul]
  · exact absurd rfl hjk

end PeirceDecomposition

/-! ### 3. Automatic outer associativity and $\Gamma$-additivity -/

section OuterAssociativity

variable {M : Type u} {Γ : Type v} [AddCommGroup M] [AddCommGroup Γ] [GammaRing M Γ]
variable {γ₀ : Γ} {e₁ : M} (pc : PeirceComplement M Γ γ₀ e₁)

/-- Automatic outer associativity of `PeirceComplement.e₂'` under right faithfulness of
$\Gamma$-multiplication: $e_2'(a\gamma b, \beta) = a\gamma e_2'(b, \beta)$. -/
theorem gmul_e₂'_assoc_of_right_nondeg
    (hnd : ∀ x : M, (∀ (α : Γ) (m : M), gmul x α m = 0) → x = 0)
    (a b : M) (β γ : Γ) :
    pc.e₂' (gmul a γ b) β = gmul a γ (pc.e₂' b β) := by
  refine sub_eq_zero.mp (hnd _ fun δ m ↦ ?_)
  rw [sub_gmul, sub_eq_zero, pc.gmul_e₂_assoc, gmul_assoc, gmul_assoc, pc.gmul_e₂_assoc]

/-- Automatic $\Gamma$-additivity of `PeirceComplement.e₂'` under right faithfulness of
$\Gamma$-multiplication: $e_2'(a, \alpha_1 + \alpha_2) = e_2'(a, \alpha_1) + e_2'(a, \alpha_2)$. -/
theorem e₂'_add_right_of_right_nondeg
    (hnd : ∀ x : M, (∀ (α : Γ) (m : M), gmul x α m = 0) → x = 0)
    (a : M) (α₁ α₂ : Γ) :
    pc.e₂' a (α₁ + α₂) = pc.e₂' a α₁ + pc.e₂' a α₂ := by
  refine sub_eq_zero.mp (hnd _ fun δ m ↦ ?_)
  rw [sub_gmul, sub_eq_zero, pc.gmul_e₂_assoc, gmul_add_mid, gmul_add_left,
    pc.gmul_e₂_assoc, pc.gmul_e₂_assoc]

/-- Automatic outer associativity of `PeirceComplement.e₂` under left faithfulness of
$\Gamma$-multiplication: $e_2(\beta, a\gamma b) = e_2(\beta, a)\gamma b$. -/
theorem e₂_gmul_assoc_of_left_nondeg
    (hnd : ∀ x : M, (∀ (α : Γ) (m : M), gmul m α x = 0) → x = 0)
    (a b : M) (β γ : Γ) :
    pc.e₂ β (gmul a γ b) = gmul (pc.e₂ β a) γ b := by
  refine sub_eq_zero.mp (hnd _ fun δ m ↦ ?_)
  rw [gmul_sub_right, sub_eq_zero, ← pc.gmul_e₂_assoc, ← gmul_assoc, pc.gmul_e₂_assoc,
    gmul_assoc]

/-- Automatic $\Gamma$-additivity of `PeirceComplement.e₂` under left faithfulness of
$\Gamma$-multiplication: $e_2(\alpha_1 + \alpha_2, a) = e_2(\alpha_1, a) + e_2(\alpha_2, a)$. -/
theorem e₂_add_left_of_left_nondeg
    (hnd : ∀ x : M, (∀ (α : Γ) (m : M), gmul m α x = 0) → x = 0)
    (α₁ α₂ : Γ) (a : M) :
    pc.e₂ (α₁ + α₂) a = pc.e₂ α₁ a + pc.e₂ α₂ a := by
  refine sub_eq_zero.mp (hnd _ fun δ m ↦ ?_)
  rw [gmul_sub_right, sub_eq_zero, ← pc.gmul_e₂_assoc, gmul_add_mid, gmul_add_right,
    pc.gmul_e₂_assoc, pc.gmul_e₂_assoc]

end OuterAssociativity

/-! ### 4. Canonical unital realization, prime-ring conditions, and non-unital separation -/

section UnitalAndPrime

variable {M : Type u} {Γ : Type v} [AddCommGroup M] [AddCommGroup Γ] [GammaRing M Γ]

/-- When $M$ admits a $\gamma_0$-unity $u$, every element $e_1 \in M$ has a canonical virtual
Peirce complement given by $e_2(\alpha, a) = (u - e_1)\alpha a$ and
$e_2'(a, \alpha) = a\alpha(u - e_1)$. -/
def ofIsGammaUnity {γ₀ : Γ} {u : M} (hu : IsGammaUnity γ₀ u) (e₁ : M) :
    PeirceComplement M Γ γ₀ e₁ where
  e₂ α a := gmul (u - e₁) α a
  e₂' a α := gmul a α (u - e₁)
  e₂_add_right α a b := gmul_add_right (u - e₁) α a b
  e₂'_add_left a b α := gmul_add_left a b α (u - e₁)
  e₂_spec a := by rw [sub_gmul, hu.gmul_left]
  e₂'_spec a := by rw [gmul_sub_right, hu.gmul_right]
  gmul_e₂_assoc a b α β := gmul_assoc a (u - e₁) b α β

/-- Evaluation of the left virtual complement operator in `PeirceComplement.ofIsGammaUnity`. -/
@[simp, grind =] theorem ofIsGammaUnity_e₂_apply {γ₀ : Γ} {u : M} (hu : IsGammaUnity γ₀ u)
    (e₁ : M) (α : Γ) (a : M) : (ofIsGammaUnity hu e₁).e₂ α a = gmul (u - e₁) α a := by rfl

/-- Evaluation of the right virtual complement operator in `PeirceComplement.ofIsGammaUnity`. -/
@[simp, grind =] theorem ofIsGammaUnity_e₂'_apply {γ₀ : Γ} {u : M} (hu : IsGammaUnity γ₀ u)
    (e₁ : M) (a : M) (α : Γ) : (ofIsGammaUnity hu e₁).e₂' a α = gmul a α (u - e₁) := by rfl

/-- In a prime $\Gamma$-ring $(M, \Gamma)$ (characterized elementwise by
$(a\gamma m)\delta b = 0$ for all $\gamma, m, \delta$ implying $a = 0$ or $b = 0$) admitting a
$\gamma_0$-unity $u$ and a nontrivial $\gamma_0$-idempotent $e_1$:
1. $M$ has trivial right annihilator ($x\alpha m = 0$ for all $\alpha, m$ implies $x = 0$);
2. $e_1$ has trivial right ternary annihilator ($(e_1\alpha m)\beta x = 0$ for all
   $\alpha, m, \beta$ implies $x = 0$);
3. the corner $e_1\gamma_0 M\gamma_0 e_1$ has trivial left ternary annihilator against $u - e_1$. -/
theorem primeUnital_conditions
    (hprime : ∀ a b : M,
      (∀ (γ : Γ) (m : M) (δ : Γ), gmul (gmul a γ m) δ b = 0) → a = 0 ∨ b = 0)
    {γ₀ : Γ} {u e₁ : M} (hu : IsGammaUnity γ₀ u)
    (he₁ : IsNontrivialGammaIdempotent γ₀ e₁) :
    (∀ x : M, (∀ (α : Γ) (m : M), gmul x α m = 0) → x = 0) ∧
      (∀ x : M, (∀ (α : Γ) (m : M) (β : Γ), gmul (gmul e₁ α m) β x = 0) → x = 0) ∧
      (∀ x : M,
        (∀ (α : Γ) (m : M) (β : Γ),
          gmul (gmul (gmul (gmul e₁ γ₀ x) γ₀ e₁) α m) β (u - e₁) = 0) →
        gmul (gmul e₁ γ₀ x) γ₀ e₁ = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hxu : ∀ (α : Γ) (m : M) (β : Γ), gmul (gmul x α m) β u = 0 := fun α m β ↦ by
      rw [hx α m, zero_gmul]
    exact (hprime x u hxu).resolve_right hu.ne_zero
  · intro x hx
    exact (hprime e₁ x hx).resolve_left he₁.ne_zero
  · intro x hx
    refine (hprime (gmul (gmul e₁ γ₀ x) γ₀ e₁) (u - e₁) hx).resolve_right fun hsub ↦ ?_
    have heq : e₁ = u := (sub_eq_zero.mp hsub).symm
    exact he₁.not_isGammaUnity (heq ▸ hu)

end UnitalAndPrime

end PeirceComplement

/-! ### 5. Non-unital separation witness: $2 \times 2$ integer matrices with even off-diagonal and
lower-right entries -/

/-- The additive subgroup of $M_2(\mathbb{Z})$ consisting of matrices whose $(0, 1)$, $(1, 0)$, and
$(1, 1)$ entries are even integers. Closed under matrix multiplication, this forms a non-unital
subring and a Barnes $\mathbb{Z}$-ring with no $\gamma$-unity for any $\gamma \in \mathbb{Z}$, yet
admitting a nontrivial $1$-idempotent with a genuine virtual Peirce complement. -/
def EvenOffDiagMat2Z : AddSubgroup (Matrix (Fin 2) (Fin 2) ℤ) where
  carrier := {A | 2 ∣ A 0 1 ∧ 2 ∣ A 1 0 ∧ 2 ∣ A 1 1}
  zero_mem' := ⟨dvd_zero 2, dvd_zero 2, dvd_zero 2⟩
  add_mem' hA hB :=
    ⟨dvd_add hA.1 hB.1, dvd_add hA.2.1 hB.2.1, dvd_add hA.2.2 hB.2.2⟩
  neg_mem' hA :=
    ⟨dvd_neg.mpr hA.1, dvd_neg.mpr hA.2.1, dvd_neg.mpr hA.2.2⟩

/-- Definitional unfolding of `GammaRing.EvenOffDiagMat2Z`. -/
theorem evenOffDiagMat2Z_def :
    EvenOffDiagMat2Z =
      { carrier := {A | 2 ∣ A 0 1 ∧ 2 ∣ A 1 0 ∧ 2 ∣ A 1 1}
        zero_mem' := ⟨dvd_zero 2, dvd_zero 2, dvd_zero 2⟩
        add_mem' := fun hA hB ↦
          ⟨dvd_add hA.1 hB.1, dvd_add hA.2.1 hB.2.1, dvd_add hA.2.2 hB.2.2⟩
        neg_mem' := fun hA ↦
          ⟨dvd_neg.mpr hA.1, dvd_neg.mpr hA.2.1, dvd_neg.mpr hA.2.2⟩ } := by rfl

/-- Membership characterization for `GammaRing.EvenOffDiagMat2Z`. -/
@[grind =] theorem mem_evenOffDiagMat2Z_iff {A : Matrix (Fin 2) (Fin 2) ℤ} :
    A ∈ EvenOffDiagMat2Z ↔ 2 ∣ A 0 1 ∧ 2 ∣ A 1 0 ∧ 2 ∣ A 1 1 := Iff.rfl

/-- Non-unital associative ring structure on `GammaRing.EvenOffDiagMat2Z` inherited from matrix
multiplication in $M_2(\mathbb{Z})$. -/
instance instNonUnitalRingEvenOffDiagMat2Z : NonUnitalRing EvenOffDiagMat2Z where
  mul A B :=
    ⟨A.1 * B.1, by
      refine ⟨?_, ?_, ?_⟩
      · change 2 ∣ ∑ k : Fin 2, A.1 0 k * B.1 k 1
        rw [Fin.sum_univ_two]
        exact dvd_add (dvd_mul_of_dvd_right B.2.1 _) (dvd_mul_of_dvd_left A.2.1 _)
      · change 2 ∣ ∑ k : Fin 2, A.1 1 k * B.1 k 0
        rw [Fin.sum_univ_two]
        exact dvd_add (dvd_mul_of_dvd_left A.2.2.1 _) (dvd_mul_of_dvd_right B.2.2.1 _)
      · change 2 ∣ ∑ k : Fin 2, A.1 1 k * B.1 k 1
        rw [Fin.sum_univ_two]
        exact dvd_add (dvd_mul_of_dvd_left A.2.2.1 _) (dvd_mul_of_dvd_left A.2.2.2 _)⟩
  left_distrib A B C := Subtype.ext (Matrix.mul_add A.1 B.1 C.1)
  right_distrib A B C := Subtype.ext (Matrix.add_mul A.1 B.1 C.1)
  zero_mul A := Subtype.ext (Matrix.zero_mul A.1)
  mul_zero A := Subtype.ext (Matrix.mul_zero A.1)
  mul_assoc A B C := Subtype.ext (Matrix.mul_assoc A.1 B.1 C.1)

/-- Canonical Barnes $\mathbb{Z}$-ring structure on `GammaRing.EvenOffDiagMat2Z` via
$(A, \gamma, B) \mapsto \gamma \bullet (A B)$. -/
instance instGammaRingEvenOffDiagMat2Z : GammaRing EvenOffDiagMat2Z ℤ where
  gmul A γ B := γ • (A * B)
  gmul_add_left A₁ A₂ γ B := by rw [add_mul, smul_add]
  gmul_add_mid A γ₁ γ₂ B := add_smul γ₁ γ₂ (A * B)
  gmul_add_right A γ B₁ B₂ := by rw [mul_add, smul_add]
  gmul_assoc A B C γ δ := by
    apply Subtype.ext
    change δ • ((γ • (A.1 * B.1)) * C.1) = γ • (A.1 * (δ • (B.1 * C.1)))
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul_comm δ γ, Matrix.mul_assoc]

/-- Underlying matrix formula for $\mathbb{Z}$-ring multiplication in
`GammaRing.EvenOffDiagMat2Z`. -/
@[simp, grind =] theorem evenOffDiagMat2Z_gmul_val (A : EvenOffDiagMat2Z) (γ : ℤ)
    (B : EvenOffDiagMat2Z) :
    (gmul A γ B).1 = γ • (A.1 * B.1) := by rfl

/-- `GammaRing.EvenOffDiagMat2Z` admits no $\gamma$-unity for any $\gamma \in \mathbb{Z}$. -/
theorem not_isGammaUnity_evenOffDiagMat2Z (γ : ℤ) (u : EvenOffDiagMat2Z) :
    ¬ IsGammaUnity γ u := by
  intro hu
  let W : EvenOffDiagMat2Z :=
    ⟨Matrix.single 0 1 2, ⟨dvd_refl 2, by simp, by simp⟩⟩
  have hWu : (gmul W γ u).1 0 1 = W.1 0 1 :=
    congrFun (congrFun (congrArg Subtype.val (hu.gmul_right W)) 0) 1
  obtain ⟨k, hk⟩ := u.2.2.2
  simp only [evenOffDiagMat2Z_gmul_val, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, W, Matrix.single_apply, Fin.isValue, Fin.reduceEq,
    and_self, and_false, ↓reduceIte, zero_mul, zero_add, zsmul_eq_mul, Int.cast_id, hk] at hWu
  have h4 : 4 * (γ * k) = 2 := by
    calc
      4 * (γ * k) = γ * (2 * (2 * k)) := by ring
      _ = 2 := hWu
  omega

/-- The elementary matrix unit $E_{00} = \mathrm{diag}(1, 0)$ in `GammaRing.EvenOffDiagMat2Z`. -/
def evenOffDiagE00 : EvenOffDiagMat2Z :=
  ⟨Matrix.single 0 0 1, mem_evenOffDiagMat2Z_iff.mpr ⟨by simp, by simp, by simp⟩⟩

/-- Definitional unfolding of `GammaRing.evenOffDiagE00`. -/
theorem evenOffDiagE00_def :
    evenOffDiagE00 =
      ⟨Matrix.single 0 0 1, mem_evenOffDiagMat2Z_iff.mpr ⟨by simp, by simp, by simp⟩⟩ := by rfl

/-- Underlying matrix of `GammaRing.evenOffDiagE00`. -/
@[simp, grind =] theorem evenOffDiagE00_val :
    evenOffDiagE00.1 = Matrix.single 0 0 1 := by rfl

/-- $E_{00}$ is a nontrivial $1$-idempotent in `GammaRing.EvenOffDiagMat2Z`. -/
theorem isNontrivialGammaIdempotent_evenOffDiagE00 :
    IsNontrivialGammaIdempotent (1 : ℤ) evenOffDiagE00 := by
  rw [isNontrivialGammaIdempotent_iff, isGammaIdempotent_iff]
  refine ⟨⟨?_, ?_⟩, not_isGammaUnity_evenOffDiagMat2Z 1 evenOffDiagE00⟩
  · intro h
    have h00 : evenOffDiagE00.1 0 0 = 0 :=
      congrFun (congrFun (congrArg Subtype.val h) 0) 0
    simp at h00
  · ext i j
    simp [evenOffDiagMat2Z_gmul_val]

/-- Explicit virtual Peirce complement of `GammaRing.evenOffDiagE00` at $\gamma_0 = 1$ in
`GammaRing.EvenOffDiagMat2Z`, given by $e_2(\alpha, A) = \alpha E_{11} A$ and
$e_2'(A, \alpha) = \alpha A E_{11}$ even though $E_{11} \notin \mathrm{EvenOffDiagMat2Z}$. -/
def evenOffDiagPeirceComplement :
    PeirceComplement EvenOffDiagMat2Z ℤ (1 : ℤ) evenOffDiagE00 where
  e₂ α A :=
    ⟨α • (Matrix.single 1 1 (1 : ℤ) * A.1), by
      refine ⟨?_, ?_, ?_⟩
      · simp [Matrix.mul_apply]
      · obtain ⟨k, hk⟩ := A.2.2.1
        refine ⟨α * k, ?_⟩
        simp [Matrix.mul_apply, hk]
        ring
      · obtain ⟨k, hk⟩ := A.2.2.2
        refine ⟨α * k, ?_⟩
        simp [Matrix.mul_apply, hk]
        ring⟩
  e₂' A α :=
    ⟨α • (A.1 * Matrix.single 1 1 (1 : ℤ)), by
      refine ⟨?_, ?_, ?_⟩
      · obtain ⟨k, hk⟩ := A.2.1
        refine ⟨α * k, ?_⟩
        simp [Matrix.mul_apply, hk]
        ring
      · simp [Matrix.mul_apply]
      · obtain ⟨k, hk⟩ := A.2.2.2
        refine ⟨α * k, ?_⟩
        simp [Matrix.mul_apply, hk]
        ring⟩
  e₂_add_right α A B := by
    apply Subtype.ext
    change α • (Matrix.single 1 1 1 * (A.1 + B.1)) =
      α • (Matrix.single 1 1 1 * A.1) + α • (Matrix.single 1 1 1 * B.1)
    rw [Matrix.mul_add, smul_add]
  e₂'_add_left A B α := by
    apply Subtype.ext
    change α • ((A.1 + B.1) * Matrix.single 1 1 1) =
      α • (A.1 * Matrix.single 1 1 1) + α • (B.1 * Matrix.single 1 1 1)
    rw [Matrix.add_mul, smul_add]
  e₂_spec A := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [evenOffDiagMat2Z_gmul_val, Matrix.mul_apply, Matrix.single_apply]
  e₂'_spec A := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [evenOffDiagMat2Z_gmul_val, Matrix.mul_apply, Matrix.single_apply]
  gmul_e₂_assoc A B α β := by
    apply Subtype.ext
    change β • ((α • (A.1 * Matrix.single 1 1 1)) * B.1) =
      α • (A.1 * (β • (Matrix.single 1 1 1 * B.1)))
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul_comm β α, Matrix.mul_assoc]

/-- Evaluation of `e₂` in `GammaRing.evenOffDiagPeirceComplement`. -/
@[simp, grind =] theorem evenOffDiagPeirceComplement_e₂_val (α : ℤ) (A : EvenOffDiagMat2Z) :
    (evenOffDiagPeirceComplement.e₂ α A).1 = α • (Matrix.single 1 1 (1 : ℤ) * A.1) := by rfl

/-- Evaluation of `e₂'` in `GammaRing.evenOffDiagPeirceComplement`. -/
@[simp, grind =] theorem evenOffDiagPeirceComplement_e₂'_val (A : EvenOffDiagMat2Z) (α : ℤ) :
    (evenOffDiagPeirceComplement.e₂' A α).1 = α • (A.1 * Matrix.single 1 1 (1 : ℤ)) := by rfl

end GammaRing

end PaperLib
