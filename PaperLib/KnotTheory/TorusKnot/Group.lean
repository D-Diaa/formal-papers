module

public import PaperLib.Algebra.Order.LeftOrderable
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.PresentedGroup

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group

/-!
# $(p, q)$-Torus Knot Groups, Seifert Center, and Non-Bi-Orderability

Presentation of the $(p, q)$-torus knot group
$G_{p,q} = \langle x, y \mid x^p = y^q \rangle$ ($p, q \in \mathbb{N}$), centrality of the Seifert
fiber element $x^p = y^q$, permutation representation into
$\mathrm{Perm}((\mathbb{Z}/p\mathbb{Z}) \times (\mathbb{Z}/q\mathbb{Z}))$, noncommutativity
$x y \neq y x$ for $p, q \ge 2$, and non-bi-orderability of $G_{p,q}$.

## Main definitions

- `PaperLib.KnotTheory.TorusKnotGroup`, `PaperLib.KnotTheory.TorusKnotGroup.x`,
  `PaperLib.KnotTheory.TorusKnotGroup.y`, `PaperLib.KnotTheory.TorusKnotGroup.lift`,
  `PaperLib.KnotTheory.TorusKnotGroup.permRep`.

## Main results

- `PaperLib.KnotTheory.TorusKnotGroup.x_pow_eq_y_pow`,
  `PaperLib.KnotTheory.TorusKnotGroup.instNontrivial`,
  `PaperLib.KnotTheory.TorusKnotGroup.x_pow_mem_center`,
  `PaperLib.KnotTheory.TorusKnotGroup.y_pow_mem_center`,
  `PaperLib.KnotTheory.TorusKnotGroup.x_mul_y_ne_y_mul_x`,
  `PaperLib.KnotTheory.TorusKnotGroup.not_mulRightMono_of_mulLeftMono`,
  `PaperLib.KnotTheory.TorusKnotGroup.not_isBiOrderable`.

## References

- G. Burde and H. Zieschang, *Knots*, 2nd ed., De Gruyter Studies in Mathematics 5, 2003,
  doi:10.1515/9783110198034.
- A. Clay and D. Rolfsen, *Ordered Groups and Topology*, GSM 176, AMS, 2016,
  doi:10.1090/gsm/176.
- B. Perron and D. Rolfsen, *On orderability of fibred knot groups*, Math. Proc. Cambridge
  Philos. Soc. 135 (2003), 147–153, doi:10.1017/s0305004103006674.
- D. Rolfsen, *Knots and Links*, Mathematics Lecture Series 7, Publish or Perish, 1976,
  ISBN 0-914098-16-0.
-/

public section

namespace PaperLib.KnotTheory

/-! ### The $(p, q)$-Torus Knot Group, Seifert Center, and Non-Bi-Orderability -/

namespace TorusKnotGroup

/-- Defining relator set $\{x_0^p x_1^{-q}\} \subseteq F_2$ of the $(p, q)$-torus knot group. -/
def relSet (p q : ℕ) : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of (0 : Fin 2) ^ p * (FreeGroup.of (1 : Fin 2) ^ q)⁻¹}

end TorusKnotGroup

/-- The $(p, q)$-torus knot group $G_{p,q} = \langle x, y \mid x^p = y^q \rangle$ ($p, q \in
\mathbb{N}$). -/
@[expose] def TorusKnotGroup (p q : ℕ) : Type := PresentedGroup (TorusKnotGroup.relSet p q)

namespace TorusKnotGroup

lemma torusKnotGroup_def (p q : ℕ) : TorusKnotGroup p q = PresentedGroup (relSet p q) := rfl

/-- Group structure on `PaperLib.KnotTheory.TorusKnotGroup`. -/
instance instGroup (p q : ℕ) : Group (TorusKnotGroup p q) :=
  inferInstanceAs (Group (PresentedGroup (relSet p q)))

/-- First generator $x = \bar{x}_0 \in G_{p,q}$. -/
def x (p q : ℕ) : TorusKnotGroup p q := PresentedGroup.of (rels := relSet p q) 0

lemma x_def (p q : ℕ) : x p q = PresentedGroup.of (rels := relSet p q) 0 := by rw [x]

/-- Second generator $y = \bar{x}_1 \in G_{p,q}$. -/
def y (p q : ℕ) : TorusKnotGroup p q := PresentedGroup.of (rels := relSet p q) 1

lemma y_def (p q : ℕ) : y p q = PresentedGroup.of (rels := relSet p q) 1 := by rw [y]

/-- Defining relation $x^p = y^q$ in $G_{p,q}$. -/
theorem x_pow_eq_y_pow (p q : ℕ) : x p q ^ p = y p q ^ q := by
  have h : PresentedGroup.mk (relSet p q)
      (FreeGroup.of (0 : Fin 2) ^ p * (FreeGroup.of (1 : Fin 2) ^ q)⁻¹) = 1 :=
    PresentedGroup.one_of_mem (rels := relSet p q) rfl
  rw [map_mul, map_inv, map_pow, map_pow] at h; exact mul_inv_eq_one.mp h

private lemma lift_rels {G : Type*} [Group G] {p q : ℕ} {u v : G} (h : u ^ p = v ^ q)
    (r : FreeGroup (Fin 2)) (hr : r ∈ relSet p q) : FreeGroup.lift ![u, v] r = 1 := by
  rcases Set.mem_singleton_iff.mp hr with rfl; simp [h]

/-- Universal lift from `PaperLib.KnotTheory.TorusKnotGroup` to any group $G$ given $u^p = v^q$. -/
def lift {G : Type*} [Group G] {p q : ℕ} (u v : G) (h : u ^ p = v ^ q) : TorusKnotGroup p q →* G :=
  PresentedGroup.toGroup (rels := relSet p q) (lift_rels h)

@[simp, grind =] lemma lift_x {G : Type*} [Group G] {p q : ℕ} (u v : G) (h : u ^ p = v ^ q) :
    lift u v h (x p q) = u :=
  PresentedGroup.toGroup.of (rels := relSet p q) (lift_rels h) (x := (0 : Fin 2))

@[simp, grind =] lemma lift_y {G : Type*} [Group G] {p q : ℕ} (u v : G) (h : u ^ p = v ^ q) :
    lift u v h (y p q) = v :=
  PresentedGroup.toGroup.of (rels := relSet p q) (lift_rels h) (x := (1 : Fin 2))

@[ext] lemma hom_ext {G : Type*} [Group G] {p q : ℕ} {f g : TorusKnotGroup p q →* G}
    (hx : f (x p q) = g (x p q)) (hy : f (y p q) = g (y p q)) : f = g :=
  PresentedGroup.ext (rels := relSet p q) fun i ↦ by fin_cases i <;> assumption

/-- `PaperLib.KnotTheory.TorusKnotGroup` is nontrivial for all $p, q \in \mathbb{N}$. -/
instance instNontrivial (p q : ℕ) : Nontrivial (TorusKnotGroup p q) := by
  let φ : TorusKnotGroup p q →* Multiplicative ℤ :=
    lift (Multiplicative.ofAdd (q : ℤ)) (Multiplicative.ofAdd (p : ℤ))
      (Multiplicative.toAdd.injective (by simp [mul_comm]))
  by_cases hpq : p = 0 ∧ q = 0
  · rcases hpq with ⟨rfl, rfl⟩
    let ψ : TorusKnotGroup 0 0 →* Multiplicative ℤ := lift (Multiplicative.ofAdd 1) 1 (by simp)
    exact ⟨⟨x 0 0, 1, fun h ↦ by simpa [ψ] using congr_arg (fun g ↦ Multiplicative.toAdd (ψ g)) h⟩⟩
  · rcases not_and_or.mp hpq with hp | hq
    · exact ⟨⟨y p q, 1, fun h ↦
        hp (by simpa [φ] using congr_arg (fun g ↦ Multiplicative.toAdd (φ g)) h)⟩⟩
    · exact ⟨⟨x p q, 1, fun h ↦
        hq (by simpa [φ] using congr_arg (fun g ↦ Multiplicative.toAdd (φ g)) h)⟩⟩

/-- The Seifert fiber power $x^p$ lies in the center $Z(G_{p,q})$. -/
theorem x_pow_mem_center (p q : ℕ) : x p q ^ p ∈ Subgroup.center (TorusKnotGroup p q) := by
  rw [Subgroup.mem_center_iff]; intro g
  have hEq : (MulAut.conj (x p q ^ p) : TorusKnotGroup p q ≃* TorusKnotGroup p q).toMonoidHom =
      MonoidHom.id (TorusKnotGroup p q) := by
    ext
    · change x p q ^ p * x p q * (x p q ^ p)⁻¹ = x p q; group
    · change x p q ^ p * y p q * (x p q ^ p)⁻¹ = y p q; rw [x_pow_eq_y_pow]; group
  exact (mul_inv_eq_iff_eq_mul.mp (DFunLike.congr_fun hEq g)).symm

/-- The Seifert fiber power $y^q = x^p$ lies in the center $Z(G_{p,q})$. -/
theorem y_pow_mem_center (p q : ℕ) : y p q ^ q ∈ Subgroup.center (TorusKnotGroup p q) :=
  x_pow_eq_y_pow p q ▸ x_pow_mem_center p q

private def sigmaX (p q : ℕ) : Equiv.Perm (ZMod p × ZMod q) where
  toFun s := (s.1 + 1, s.2)
  invFun s := (s.1 - 1, s.2)
  left_inv s := by ext <;> simp
  right_inv s := by ext <;> simp

private def sigmaY (p q : ℕ) : Equiv.Perm (ZMod p × ZMod q) where
  toFun s := (s.1, if s.1 = 0 then s.2 + 1 else s.2)
  invFun s := (s.1, if s.1 = 0 then s.2 - 1 else s.2)
  left_inv s := Prod.ext rfl (by dsimp only; split_ifs <;> simp)
  right_inv s := Prod.ext rfl (by dsimp only; split_ifs <;> simp)

private lemma sigmaX_pow_apply (p q : ℕ) (s : ZMod p × ZMod q) :
    ∀ n : ℕ, (sigmaX p q ^ n) s = (s.1 + n, s.2)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', Equiv.Perm.mul_apply, sigmaX_pow_apply p q s n]
    simp [sigmaX, Nat.cast_add, add_assoc]

private lemma sigmaY_pow_apply (p q : ℕ) (s : ZMod p × ZMod q) :
    ∀ n : ℕ, (sigmaY p q ^ n) s = (s.1, if s.1 = 0 then s.2 + n else s.2)
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ', Equiv.Perm.mul_apply, sigmaY_pow_apply p q s n]
    dsimp only [sigmaY, Equiv.coe_fn_mk]; split_ifs <;> simp [Nat.cast_add, add_assoc]

/-- Permutation representation $G_{p,q} \to \mathrm{Perm}((\mathbb{Z}/p\mathbb{Z}) \times
(\mathbb{Z}/q\mathbb{Z}))$. -/
def permRep (p q : ℕ) : TorusKnotGroup p q →* Equiv.Perm (ZMod p × ZMod q) :=
  lift (sigmaX p q) (sigmaY p q) (by ext s <;> simp [sigmaX_pow_apply, sigmaY_pow_apply])

@[simp, grind =] lemma permRep_x_apply (p q : ℕ) (s : ZMod p × ZMod q) :
    permRep p q (x p q) s = (s.1 + 1, s.2) := by simp [permRep, sigmaX]

@[simp, grind =] lemma permRep_y_apply (p q : ℕ) (s : ZMod p × ZMod q) :
    permRep p q (y p q) s = (s.1, if s.1 = 0 then s.2 + 1 else s.2) := by simp [permRep, sigmaY]

/-- Whenever $p \ge 2$ and $q \ge 2$, the generators $x$ and $y$ of $G_{p,q}$ do not commute. -/
theorem x_mul_y_ne_y_mul_x {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    x p q * y p q ≠ y p q * x p q := by
  intro h
  have h1 := Equiv.Perm.ext_iff.mp (congr_arg (permRep p q) h) (0, 0)
  simp only [map_mul, Equiv.Perm.mul_apply, permRep_x_apply, permRep_y_apply, zero_add] at h1
  have hp1 : Fact (1 < p) := ⟨by omega⟩
  have hq1 : Fact (1 < q) := ⟨by omega⟩
  have h10p : (1 : ZMod p) ≠ 0 := one_ne_zero
  simp only [↓reduceIte, h10p, Prod.mk.injEq] at h1
  exact (one_ne_zero : (1 : ZMod q) ≠ 0) h1.2

/-- Whenever $p \ge 2$ and $q \ge 2$, no linear order on $G_{p,q}$ can be simultaneously left- and
right-monotone. -/
theorem not_mulRightMono_of_mulLeftMono {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    [LinearOrder (TorusKnotGroup p q)] [MulLeftMono (TorusKnotGroup p q)] :
    ¬ MulRightMono (TorusKnotGroup p q) := fun hR ↦
  x_mul_y_ne_y_mul_x hp hq
    (Commute.of_pow_left (by omega)
      (Subgroup.mem_center_iff.mp (x_pow_mem_center p q) (y p q)).symm).eq

/-- Whenever $p \ge 2$ and $q \ge 2$, $G_{p,q}$ admits no bi-invariant linear order. -/
theorem not_isBiOrderable {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ¬ Group.IsBiOrderable (TorusKnotGroup p q) := by
  rw [Group.isBiOrderable_iff_exists_mulMono]
  rintro ⟨l, hL, hR⟩
  exact @not_mulRightMono_of_mulLeftMono p q hp hq l hL hR

end TorusKnotGroup

end PaperLib.KnotTheory
