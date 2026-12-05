module

public import PaperLib.RingTheory.FormalGroup.DieudonneModule.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs

import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Cyclic Honda Dieudonné Modules and Separating Witnesses

Cyclic rank-$h$ Honda Dieudonné modules $D_{p, h}(W, e)$ over a commutative ring $W$ equipped with
an automorphism $e : W \simeq_{+\ast} W$: standard $W$-basis, freeness and finrank $h$, cyclic
Frobenius and Verschiebung operators with $h$-fold iterate formulas, the Verschiebung image
submodule and tangent-space quotient equivalence
$D_{p, h}(W, e) / \mathcal{V}_h(D_{p, h}(W, e)) \simeq_W W / p W$, rank separation across distinct
positive heights, and separating witnesses for non-fixed scalar action and invariant versus
non-invariant submodules.

## Main declarations

- `HondaDieudonneModule`, `HondaDieudonneModule.equivFun`, `HondaDieudonneModule.basis`,
  `HondaDieudonneModule.instModuleFree`, `HondaDieudonneModule.instModuleFinite`,
  `HondaDieudonneModule.finrank_eq`, `HondaDieudonneModule.instDieudonneModule`.
- `HondaDieudonneModule.verschiebung_iterate_basis_zero`, `HondaDieudonneModule.frob_basis_zero`,
  `HondaDieudonneModule.verschiebung_iterate_self_toFun`,
  `HondaDieudonneModule.frob_iterate_self_toFun`, `HondaDieudonneModule.mem_range_verschiebung_iff`,
  `HondaDieudonneModule.verschiebungRangeSubmodule`,
  `HondaDieudonneModule.tangentQuotientLinearEquiv`.
- `HondaDieudonneModule.nonempty_linearEquiv_iff`,
  `HondaDieudonneModule.nonempty_dieudonneEquiv_iff`,
  `HondaDieudonneModule.isEmpty_dieudonneEquiv_of_ne`.
- `DieudonneHom.exists_smul_not_commute_frob`, `Submodule.exists_proper_isDieudonneSubmodule`,
  `Submodule.exists_proper_not_isDieudonneSubmodule`.
-/

@[expose] public section

/-! ### Cyclic Honda Dieudonné modules of rank $h$ -/

/-- The cyclic rank-$h$ Honda Dieudonné module $D_{p, h}(W, e)$ over a commutative ring $W$ with
automorphism $e : W \simeq_{+\ast} W$, wrapping coordinate tuples in $\mathrm{Fin}(h) \to W$. -/
@[nolint unusedArguments]
structure HondaDieudonneModule (p : ℕ) (h : ℕ+) (W : Type*) [CommRing W] (e : W ≃+* W) where
  /-- Underlying coordinate tuple in $\mathrm{Fin}(h) \to W$. -/
  toFun : Fin h → W

namespace HondaDieudonneModule
section ModuleStructure
variable (p : ℕ) (h : ℕ+) (W : Type*) [CommRing W] (e : W ≃+* W)
variable {p h W e} in
/-- Two elements of `HondaDieudonneModule p h W e` are equal if all their coordinates agree. -/
@[ext] theorem ext {x y : HondaDieudonneModule p h W e}
    (hxy : ∀ i : Fin h, x.toFun i = y.toFun i) :
    x = y := by cases x; cases y; congr; exact funext hxy

/-- Zero tuple in `HondaDieudonneModule p h W e`. -/
instance instZero : Zero (HondaDieudonneModule p h W e) := ⟨⟨0⟩⟩

/-- Coordinatewise addition on `HondaDieudonneModule p h W e`. -/
instance instAdd : Add (HondaDieudonneModule p h W e) := ⟨fun x y ↦ ⟨x.toFun + y.toFun⟩⟩

/-- Coordinatewise negation on `HondaDieudonneModule p h W e`. -/
instance instNeg : Neg (HondaDieudonneModule p h W e) := ⟨fun x ↦ ⟨-x.toFun⟩⟩

/-- Coordinatewise subtraction on `HondaDieudonneModule p h W e`. -/
instance instSub : Sub (HondaDieudonneModule p h W e) := ⟨fun x y ↦ ⟨x.toFun - y.toFun⟩⟩

/-- Coordinatewise scalar multiplication on `HondaDieudonneModule p h W e`. -/
instance instSMul {R : Type*} [SMul R W] : SMul R (HondaDieudonneModule p h W e) :=
  ⟨fun r x ↦ ⟨r • x.toFun⟩⟩
variable {p h W e}
/-- Every coordinate of `0 : HondaDieudonneModule p h W e` is `0`. -/
@[simp, grind =] theorem zero_toFun (i : Fin h) :
    (0 : HondaDieudonneModule p h W e).toFun i = 0 := rfl

/-- Addition in `HondaDieudonneModule p h W e` acts coordinatewise. -/
@[simp, grind =] theorem add_toFun (x y : HondaDieudonneModule p h W e) (i : Fin h) :
    (x + y).toFun i = x.toFun i + y.toFun i := rfl

/-- Negation in `HondaDieudonneModule p h W e` acts coordinatewise. -/
@[simp, grind =] theorem neg_toFun (x : HondaDieudonneModule p h W e) (i : Fin h) :
    (-x).toFun i = -x.toFun i := rfl

/-- Subtraction in `HondaDieudonneModule p h W e` acts coordinatewise. -/
@[simp, grind =] theorem sub_toFun (x y : HondaDieudonneModule p h W e) (i : Fin h) :
    (x - y).toFun i = x.toFun i - y.toFun i := rfl

/-- Scalar multiplication in `HondaDieudonneModule p h W e` acts coordinatewise. -/
@[simp, grind =] theorem smul_toFun {R : Type*} [SMul R W] (r : R)
    (x : HondaDieudonneModule p h W e) (i : Fin h) : (r • x).toFun i = r • x.toFun i := rfl
variable (p h W e)
/-- Additive abelian group structure on `HondaDieudonneModule p h W e`. -/
instance instAddCommGroup : AddCommGroup (HondaDieudonneModule p h W e) :=
  Function.Injective.addCommGroup toFun (fun _ _ hxy ↦ ext (congrFun hxy))
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- $W$-module structure on `HondaDieudonneModule p h W e`. -/
instance instModule : Module W (HondaDieudonneModule p h W e) :=
  Function.Injective.module W ⟨⟨toFun, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ hxy ↦ ext (congrFun hxy)) (fun _ _ ↦ rfl)

/-- Coordinate $W$-linear equivalence $D_{p, h}(W, e) \simeq_W (\mathrm{Fin}(h) \to W)$. -/
def equivFun : HondaDieudonneModule p h W e ≃ₗ[W] (Fin h → W) :=
  ⟨⟨⟨toFun, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `HondaDieudonneModule.equivFun`. -/
theorem equivFun_def : equivFun p h W e =
    ⟨⟨⟨toFun, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

variable {p h W e} in
/-- Applying `equivFun p h W e` extracts the underlying coordinate tuple. -/
@[simp, grind =] theorem equivFun_apply (x : HondaDieudonneModule p h W e) :
    equivFun p h W e x = x.toFun := rfl

variable {p h W e} in
/-- The coordinate tuple of `(equivFun p h W e).symm f` is `f`. -/
@[simp, grind =] theorem equivFun_symm_toFun (f : Fin h → W) :
    ((equivFun p h W e).symm f).toFun = f := rfl

/-- Standard $W$-basis $e_0, \dots, e_{h - 1}$ of `HondaDieudonneModule p h W e`. -/
noncomputable def basis : Module.Basis (Fin h) W (HondaDieudonneModule p h W e) :=
  (Pi.basisFun W (Fin h)).map (equivFun p h W e).symm

/-- Definitional unfolding of `HondaDieudonneModule.basis`. -/
theorem basis_def : basis p h W e = (Pi.basisFun W (Fin h)).map (equivFun p h W e).symm := rfl

variable {p h W e} in
/-- The $j$-th coordinate of the $i$-th standard basis vector is $\delta_{j, i}$. -/
@[simp, grind =] theorem basis_toFun (i j : Fin h) :
    (basis p h W e i).toFun j = if j = i then 1 else 0 := by
  simp [basis_def, Pi.basisFun_apply, Pi.single_apply]

/-- `HondaDieudonneModule p h W e` is a free $W$-module. -/
instance instModuleFree : Module.Free W (HondaDieudonneModule p h W e) :=
  Module.Free.of_basis (basis p h W e)

/-- `HondaDieudonneModule p h W e` is a finitely generated $W$-module. -/
instance instModuleFinite : Module.Finite W (HondaDieudonneModule p h W e) :=
  Module.Finite.of_basis (basis p h W e)

/-- Over any nontrivial commutative ring $W$, `finrank` of `HondaDieudonneModule p h W e` is $h$. -/
theorem finrank_eq [Nontrivial W] : Module.finrank W (HondaDieudonneModule p h W e) = h := by
  rw [Module.finrank_eq_card_basis (basis p h W e), Fintype.card_fin]

/-- Over any nontrivial commutative ring $W$, `HondaDieudonneModule p h W e` is nontrivial. -/
instance instNontrivial [Nontrivial W] : Nontrivial (HondaDieudonneModule p h W e) :=
  ⟨⟨basis p h W e 0, 0, fun h0 ↦ one_ne_zero (α := W) <| by
    simpa [basis_toFun] using congrArg (fun z ↦ z.toFun 0) h0⟩⟩
end ModuleStructure

section DieudonneStructure
variable (p : ℕ) (h : ℕ+) (W : Type*) [CommRing W] (e : W ≃+* W)

/-- Coordinate formula for $\mathcal{F}_h$ on `HondaDieudonneModule p h W e`. -/
def frobFun (x : HondaDieudonneModule p h W e) (i : Fin h) : W :=
  if hi : (i : ℕ) + 1 < (h : ℕ) then (p : W) * e (x.toFun ⟨(i : ℕ) + 1, hi⟩)
  else e (x.toFun ⟨0, h.pos⟩)

/-- Coordinate formula for $\mathcal{V}_h$ on `HondaDieudonneModule p h W e`. -/
def verschiebungFun (x : HondaDieudonneModule p h W e) (i : Fin h) : W :=
  if (i : ℕ) = 0 then (p : W) * e.symm (x.toFun ⟨(h : ℕ) - 1, Nat.sub_lt h.pos Nat.one_pos⟩)
  else e.symm (x.toFun ⟨(i : ℕ) - 1, by omega⟩)

/-- Cyclic rank-$h$ Honda Dieudonné module structure on `HondaDieudonneModule p h W e`. -/
instance instDieudonneModule :
    DieudonneModule p e.toRingHom (HondaDieudonneModule p h W e) where
  frob :=
    ⟨⟨fun x ↦ ⟨frobFun p h W e x⟩,
      fun _ _ ↦ by ext i; dsimp [frobFun]; split_ifs <;> simp [mul_add]⟩,
      fun _ _ ↦ by ext i; dsimp [frobFun]; split_ifs <;> simp [map_mul]; ring⟩
  verschiebung :=
    ⟨⟨fun x ↦ ⟨verschiebungFun p h W e x⟩,
      by ext i; dsimp [verschiebungFun]; split_ifs <;> simp⟩,
      fun _ _ ↦ by ext i; dsimp [verschiebungFun]; split_ifs <;> simp [mul_add]⟩
  verschiebung_smul w x := by
    ext i; dsimp [verschiebungFun]; split_ifs
    · simp only [map_mul, RingEquiv.symm_apply_apply]; ring
    · simp
  frob_verschiebung x := by
    ext i; have hh : 0 < (h : ℕ) := h.pos; have hiLt : (i : ℕ) < (h : ℕ) := i.isLt
    change frobFun p h W e ⟨verschiebungFun p h W e x⟩ i = (p : W) * x.toFun i
    dsimp only [frobFun]; split_ifs with hi <;> dsimp only [verschiebungFun]
    · rw [ite_eq_right (by omega), e.apply_symm_apply]
      exact congrArg ((p : W) * x.toFun ·) (Fin.ext (by dsimp only; omega))
    · rw [ite_eq_left rfl, map_mul, map_natCast, e.apply_symm_apply]
      exact congrArg ((p : W) * x.toFun ·) (Fin.ext (by dsimp only; omega))
  verschiebung_frob x := by
    ext i; have hh : 0 < (h : ℕ) := h.pos; have hiLt : (i : ℕ) < (h : ℕ) := i.isLt
    change verschiebungFun p h W e ⟨frobFun p h W e x⟩ i = (p : W) * x.toFun i
    dsimp only [verschiebungFun]; split_ifs with hi <;> dsimp only [frobFun]
    · rw [dite_eq_right (by omega), e.symm_apply_apply]
      exact congrArg ((p : W) * x.toFun ·) (Fin.ext (by dsimp only; omega))
    · rw [dite_eq_left (by omega), map_mul, map_natCast, e.symm_apply_apply]
      exact congrArg ((p : W) * x.toFun ·) (Fin.ext (by dsimp only; omega))
variable {p h W e}

/-- Coordinate formula for $\mathcal{F}_h$ on `HondaDieudonneModule p h W e`. -/
theorem frob_toFun (x : HondaDieudonneModule p h W e) (i : Fin h) :
    (DieudonneModule.frob p (σ := e.toRingHom) x).toFun i =
      if hi : (i : ℕ) + 1 < (h : ℕ) then (p : W) * e (x.toFun ⟨(i : ℕ) + 1, hi⟩)
      else e (x.toFun ⟨0, h.pos⟩) := rfl

/-- Coordinate formula for $\mathcal{V}_h$ on `HondaDieudonneModule p h W e`. -/
theorem verschiebung_toFun (x : HondaDieudonneModule p h W e) (i : Fin h) :
    (DieudonneModule.verschiebung p e.toRingHom x).toFun i =
      if (i : ℕ) = 0 then
        (p : W) * e.symm (x.toFun ⟨(h : ℕ) - 1, Nat.sub_lt h.pos Nat.one_pos⟩)
      else e.symm (x.toFun ⟨(i : ℕ) - 1, by omega⟩) := rfl

/-- For $i + 1 < h$, the $i$-th coordinate of $\mathcal{F}_h(x)$ is $p \cdot e(x_{i + 1})$. -/
@[simp] theorem frob_toFun_of_succ_lt (x : HondaDieudonneModule p h W e) {i : Fin h}
    (hi : (i : ℕ) + 1 < (h : ℕ)) : (DieudonneModule.frob p (σ := e.toRingHom) x).toFun i =
      (p : W) * e (x.toFun ⟨(i : ℕ) + 1, hi⟩) := by rw [frob_toFun, dite_eq_left hi]

/-- The last coordinate of $\mathcal{F}_h(x)$ is $e(x_0)$. -/
@[simp] theorem frob_toFun_last (x : HondaDieudonneModule p h W e) :
    (DieudonneModule.frob p (σ := e.toRingHom) x).toFun
        ⟨(h : ℕ) - 1, Nat.sub_lt h.pos Nat.one_pos⟩ = e (x.toFun ⟨0, h.pos⟩) := by
  have hp : 0 < (h : ℕ) := h.pos; rw [frob_toFun, dite_eq_right (by dsimp only; omega)]

/-- Degree-zero coordinate of $\mathcal{V}_h(x)$ on `HondaDieudonneModule p h W e`. -/
theorem verschiebung_toFun_zero (x : HondaDieudonneModule p h W e) :
    (DieudonneModule.verschiebung p e.toRingHom x).toFun ⟨0, h.pos⟩ =
      (p : W) * e.symm (x.toFun ⟨(h : ℕ) - 1, Nat.sub_lt h.pos Nat.one_pos⟩) := by
  rw [verschiebung_toFun, ite_eq_left rfl]

/-- Nonzero-coordinate shift formula for $\mathcal{V}_h(x)$ on `HondaDieudonneModule p h W e`. -/
theorem verschiebung_toFun_of_ne_zero (x : HondaDieudonneModule p h W e) {i : Fin h}
    (hi : (i : ℕ) ≠ 0) : (DieudonneModule.verschiebung p e.toRingHom x).toFun i =
      e.symm (x.toFun ⟨(i : ℕ) - 1, by omega⟩) := by rw [verschiebung_toFun, ite_eq_right hi]

/-- Verschiebung shifts standard basis vectors $\mathcal{V}_h(e_k) = e_{k + 1}$ for $k + 1 < h$. -/
theorem verschiebung_basis_of_succ_lt {k : ℕ} (hk : k + 1 < (h : ℕ)) :
    DieudonneModule.verschiebung p e.toRingHom (basis p h W e ⟨k, by omega⟩) =
      basis p h W e ⟨k + 1, hk⟩ := by
  ext j; by_cases hj0 : (j : ℕ) = 0
  · have hne1 : j ≠ ⟨k + 1, hk⟩ :=
      fun hEq ↦ by have := congrArg Fin.val hEq; dsimp at this; omega
    have hnelast :
        (⟨(h : ℕ) - 1, Nat.sub_lt h.pos Nat.one_pos⟩ : Fin h) ≠ ⟨k, by omega⟩ :=
      fun hEq ↦ by have := congrArg Fin.val hEq; dsimp at this; omega
    rw [verschiebung_toFun, ite_eq_left hj0, basis_toFun, ite_eq_right hnelast,
      basis_toFun, ite_eq_right hne1, map_zero, mul_zero]
  · rw [verschiebung_toFun, ite_eq_right hj0, basis_toFun, basis_toFun]
    by_cases hjk : (j : ℕ) = k + 1
    · rw [ite_eq_left (Fin.ext (by dsimp only; omega)), ite_eq_left (Fin.ext hjk), map_one]
    · have h1 : (⟨(j : ℕ) - 1, by omega⟩ : Fin h) ≠ ⟨k, by omega⟩ :=
        fun hEq ↦ hjk (by have := congrArg Fin.val hEq; dsimp at this; omega)
      rw [ite_eq_right h1, ite_eq_right (fun hEq ↦ hjk (congrArg Fin.val hEq)), map_zero]

/-- Cyclic Verschiebung action on $e_0$: $\mathcal{V}_h^i(e_0) = e_i$ for every $0 \le i < h$. -/
theorem verschiebung_iterate_basis_zero {i : ℕ} (hi : i < (h : ℕ)) :
    (DieudonneModule.verschiebung p e.toRingHom)^[i] (basis p h W e 0) =
      basis p h W e ⟨i, hi⟩ := by
  rw [show (0 : Fin h) = ⟨0, h.pos⟩ from Fin.ext (Nat.zero_mod h)]
  induction i with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih (by omega), verschiebung_basis_of_succ_lt hi]

/-- Action of $\mathcal{F}_h$ on $e_0$: $\mathcal{F}_h(e_0) = e_{h - 1}$. -/
theorem frob_basis_zero :
    DieudonneModule.frob p (σ := e.toRingHom) (basis p h W e 0) =
      basis p h W e ⟨(h : ℕ) - 1, Nat.sub_lt h.pos Nat.one_pos⟩ := by
  rw [show (0 : Fin h) = ⟨0, h.pos⟩ from Fin.ext (Nat.zero_mod h)]
  ext j; have hh : 0 < (h : ℕ) := h.pos; have hjLt : (j : ℕ) < (h : ℕ) := j.isLt
  by_cases hj : (j : ℕ) + 1 < (h : ℕ)
  · have hne0 : (⟨(j : ℕ) + 1, hj⟩ : Fin h) ≠ ⟨0, h.pos⟩ :=
      fun hEq ↦ by have := congrArg Fin.val hEq; dsimp at this; omega
    have hnelast : j ≠ ⟨(h : ℕ) - 1, Nat.sub_lt h.pos Nat.one_pos⟩ :=
      fun hEq ↦ by have := congrArg Fin.val hEq; dsimp at this; omega
    rw [frob_toFun_of_succ_lt _ hj, basis_toFun, ite_eq_right hne0, map_zero, mul_zero,
      basis_toFun, ite_eq_right hnelast]
  · rw [show j = ⟨(h : ℕ) - 1, Nat.sub_lt h.pos Nat.one_pos⟩ from
        Fin.ext (by dsimp only; omega),
      frob_toFun_last, basis_toFun, ite_eq_left rfl, map_one, basis_toFun, ite_eq_left rfl]

private lemma verschiebung_iterate_toFun_of_le {r : ℕ} (hr : r ≤ (h : ℕ))
    (x : HondaDieudonneModule p h W e) (i : Fin h) :
    ((DieudonneModule.verschiebung p e.toRingHom)^[r] x).toFun i =
      if hri : r ≤ (i : ℕ) then (e.symm^[r]) (x.toFun ⟨(i : ℕ) - r, by omega⟩)
      else (p : W) * (e.symm^[r]) (x.toFun ⟨(i : ℕ) + (h : ℕ) - r, by omega⟩) := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
    have hh : 0 < (h : ℕ) := h.pos; have hiLt : (i : ℕ) < (h : ℕ) := i.isLt
    rw [Function.iterate_succ_apply', verschiebung_toFun]; split_ifs with hi0 hri
    · omega
    · rw [ih (by omega) ⟨(h : ℕ) - 1, Nat.sub_lt h.pos Nat.one_pos⟩,
        dite_eq_left (by dsimp only; omega)]
      simp only [Function.iterate_succ_apply']
      exact congrArg ((p : W) * e.symm ·) (congrArg (e.symm^[r])
        (congrArg x.toFun (Fin.ext (by dsimp only; omega))))
    · rw [ih (by omega) ⟨(i : ℕ) - 1, by omega⟩, dite_eq_left (by dsimp only; omega)]
      simp only [Function.iterate_succ_apply']
      exact congrArg e.symm (congrArg (e.symm^[r])
        (congrArg x.toFun (Fin.ext (by dsimp only; omega))))
    · rw [ih (by omega) ⟨(i : ℕ) - 1, by omega⟩, dite_eq_right (by dsimp only; omega)]
      simp only [map_mul, map_natCast, Function.iterate_succ_apply']
      exact congrArg ((p : W) * e.symm ·) (congrArg (e.symm^[r])
        (congrArg x.toFun (Fin.ext (by dsimp only; omega))))

/-- $h$-fold Verschiebung iterate formula:
$(\mathcal{V}_h^h x)_i = p \cdot (e^{-1})^h(x_i)$ for every $0 \le i < h$. -/
theorem verschiebung_iterate_self_toFun (x : HondaDieudonneModule p h W e) (i : Fin h) :
    ((DieudonneModule.verschiebung p e.toRingHom)^[(h : ℕ)] x).toFun i =
      (p : W) * (e.symm^[(h : ℕ)]) (x.toFun i) := by
  rw [verschiebung_iterate_toFun_of_le le_rfl x i, dite_eq_right (not_le_of_gt i.isLt)]
  exact congrArg ((p : W) * (e.symm^[(h : ℕ)]) ·)
    (congrArg x.toFun (Fin.ext (by dsimp only; omega)))

private lemma frob_iterate_toFun_of_le {r : ℕ} (hr : r ≤ (h : ℕ))
    (x : HondaDieudonneModule p h W e) (i : Fin h) :
    ((DieudonneModule.frob p (σ := e.toRingHom))^[r] x).toFun i =
      if hir : (i : ℕ) + r < (h : ℕ) then
        (p : W) ^ r * (e^[r]) (x.toFun ⟨(i : ℕ) + r, hir⟩)
      else (p : W) ^ (r - 1) * (e^[r]) (x.toFun ⟨(i : ℕ) + r - (h : ℕ), by omega⟩) := by
  induction r generalizing i with
  | zero => simp [i.isLt]
  | succ r ih =>
    have hh : 0 < (h : ℕ) := h.pos; have hiLt : (i : ℕ) < (h : ℕ) := i.isLt
    rw [Function.iterate_succ_apply', frob_toFun]; split_ifs with hi1 hir
    · rw [ih (by omega) ⟨(i : ℕ) + 1, hi1⟩, dite_eq_left (by dsimp only; omega)]
      simp only [map_mul, map_pow, map_natCast, Function.iterate_succ_apply', pow_succ']
      have hidx : (⟨(⟨(i : ℕ) + 1, hi1⟩ : Fin h).val + r, by dsimp only; omega⟩ : Fin h) =
          ⟨(i : ℕ) + (r + 1), hir⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx]; ring
    · rw [ih (by omega) ⟨(i : ℕ) + 1, hi1⟩, dite_eq_right (by dsimp only; omega)]
      have hrpos : 1 ≤ r := by omega
      have hpow : (p : W) * (p : W) ^ (r - 1) = (p : W) ^ r := by
        conv_rhs => rw [← Nat.sub_add_cancel hrpos]; rw [pow_succ']
      have hidx : (⟨(i : ℕ) + 1 + r - (h : ℕ), by omega⟩ : Fin h) =
          ⟨(i : ℕ) + (r + 1) - (h : ℕ), by omega⟩ := Fin.ext (by dsimp only; omega)
      simp only [map_mul, map_pow, map_natCast, Function.iterate_succ_apply',
        Nat.add_sub_cancel, ← mul_assoc, hpow, hidx]
    · omega
    · rw [ih (by omega) ⟨0, h.pos⟩, dite_eq_left (by dsimp only; omega)]
      have hidx : (⟨0 + r, by omega⟩ : Fin h) =
          ⟨(i : ℕ) + (r + 1) - (h : ℕ), by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      simp only [map_mul, map_pow, map_natCast, Function.iterate_succ_apply',
        Nat.add_sub_cancel, hidx]

/-- $h$-fold Frobenius iterate formula:
$(\mathcal{F}_h^h x)_i = p^{h - 1} \cdot e^h(x_i)$ for every $0 \le i < h$. -/
theorem frob_iterate_self_toFun (x : HondaDieudonneModule p h W e) (i : Fin h) :
    ((DieudonneModule.frob p (σ := e.toRingHom))^[(h : ℕ)] x).toFun i =
      (p : W) ^ ((h : ℕ) - 1) * (e^[(h : ℕ)]) (x.toFun i) := by
  rw [frob_iterate_toFun_of_le le_rfl x i, dite_eq_right (by omega)]
  exact congrArg ((p : W) ^ ((h : ℕ) - 1) * (e^[(h : ℕ)]) ·)
    (congrArg x.toFun (Fin.ext (by dsimp only; omega)))

/-- Characterization of the image of Verschiebung:
$x \in \mathrm{range}(\mathcal{V}_h)$ if and only if $p \mid x_0$ in $W$. -/
theorem mem_range_verschiebung_iff (x : HondaDieudonneModule p h W e) :
    x ∈ Set.range (DieudonneModule.verschiebung p e.toRingHom) ↔
      (p : W) ∣ x.toFun ⟨0, h.pos⟩ := by
  refine ⟨fun ⟨y, hy⟩ ↦
      ⟨e.symm (y.toFun ⟨(h : ℕ) - 1, Nat.sub_lt h.pos Nat.one_pos⟩),
        hy ▸ verschiebung_toFun_zero y⟩, fun ⟨a, ha⟩ ↦ ?_⟩
  refine ⟨⟨fun j ↦
    if hj : (j : ℕ) + 1 < (h : ℕ) then e (x.toFun ⟨(j : ℕ) + 1, hj⟩) else e a⟩, ?_⟩
  ext i; have hh : 0 < (h : ℕ) := h.pos; have hiLt : (i : ℕ) < (h : ℕ) := i.isLt
  rw [verschiebung_toFun]; split_ifs with hi0
  · have hi : i = ⟨0, h.pos⟩ := Fin.ext hi0
    dsimp only; rw [hi, ha, dite_eq_right (by omega), e.symm_apply_apply]
  · have hjlt : (i : ℕ) - 1 + 1 < (h : ℕ) := by omega
    dsimp only; rw [dite_eq_left hjlt, e.symm_apply_apply]
    exact congrArg x.toFun (Fin.ext (by dsimp only; omega))

variable (p h W e) in
/-- Image $\mathcal{V}_h(D_{p, h}(W, e))$ bundled as a $W$-submodule. -/
def verschiebungRangeSubmodule : Submodule W (HondaDieudonneModule p h W e) where
  carrier := Set.range (DieudonneModule.verschiebung p e.toRingHom)
  zero_mem' := ⟨0, map_zero _⟩
  add_mem' := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add _ x y⟩
  smul_mem' := by
    rintro w _ ⟨x, rfl⟩
    exact ⟨e w • x, DieudonneModule.verschiebung_sigma_smul p e.toRingHom w x⟩

/-- Definitional unfolding of `HondaDieudonneModule.verschiebungRangeSubmodule`. -/
theorem verschiebungRangeSubmodule_def :
    (verschiebungRangeSubmodule p h W e : Set (HondaDieudonneModule p h W e)) =
      Set.range (DieudonneModule.verschiebung p e.toRingHom) := rfl

/-- An element $x \in D_{p, h}(W, e)$ lies in the Verschiebung image submodule iff $p \mid x_0$. -/
@[simp, grind =] theorem mem_verschiebungRangeSubmodule_iff {x : HondaDieudonneModule p h W e} :
    x ∈ verschiebungRangeSubmodule p h W e ↔ (p : W) ∣ x.toFun ⟨0, h.pos⟩ :=
  mem_range_verschiebung_iff x

/-- `verschiebungRangeSubmodule` is an invariant Dieudonné submodule. -/
instance instIsDieudonneSubmoduleVerschiebungRange :
    Submodule.IsDieudonneSubmodule p e.toRingHom (verschiebungRangeSubmodule p h W e) where
  frob_mem _ hx := by
    rcases hx with ⟨y, rfl⟩
    rw [mem_verschiebungRangeSubmodule_iff, DieudonneModule.frob_verschiebung_apply, smul_toFun,
      smul_eq_mul]
    exact dvd_mul_right (p : W) _
  verschiebung_mem x _ := ⟨x, rfl⟩

variable (p h W e) in
/-- Canonical $W$-linear equivalence $D_{p, h}(W, e) / \mathcal{V}_h(D_{p, h}(W, e)) \simeq_W
W / p W$, lifting $\overline{w} \in W / p W$ to $\overline{w \cdot e_0}$. -/
noncomputable def tangentQuotientLinearEquiv :
    (HondaDieudonneModule p h W e ⧸ verschiebungRangeSubmodule p h W e) ≃ₗ[W]
      (W ⧸ Ideal.span {(p : W)}) where
  toLinearMap :=
    let ev0 : HondaDieudonneModule p h W e →ₗ[W] W ⧸ Ideal.span {(p : W)} :=
      ⟨⟨fun x ↦ Ideal.Quotient.mk (Ideal.span {(p : W)}) (x.toFun ⟨0, h.pos⟩),
        fun _ _ ↦ by simp⟩,
        fun _ _ ↦ by simp only [smul_toFun, smul_eq_mul, RingHom.id_apply]; rfl⟩
    Submodule.liftQ (verschiebungRangeSubmodule p h W e) ev0 fun _ hx ↦ by
      rw [LinearMap.mem_ker]; change Ideal.Quotient.mk _ _ = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact mem_verschiebungRangeSubmodule_iff.mp hx
  invFun :=
    have hzero : (⟨0, h.pos⟩ : Fin h) = 0 := (Fin.ext (Nat.zero_mod h)).symm
    Submodule.liftQ (Ideal.span {(p : W)}) ((verschiebungRangeSubmodule p h W e).mkQ.comp
      (LinearMap.toSpanSingleton W (HondaDieudonneModule p h W e) (basis p h W e 0)))
      fun _ hw ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, mem_verschiebungRangeSubmodule_iff,
          LinearMap.toSpanSingleton_apply, smul_toFun, basis_toFun, hzero, ite_eq_left rfl,
          smul_eq_mul, mul_one]; exact Ideal.mem_span_singleton.mp hw
  left_inv q := Quotient.inductionOn' q fun x ↦ by
    change Submodule.Quotient.mk (x.toFun ⟨0, h.pos⟩ • basis p h W e 0) =
      Submodule.Quotient.mk x
    rw [Submodule.Quotient.eq, mem_verschiebungRangeSubmodule_iff, sub_toFun, smul_toFun,
      basis_toFun, (Fin.ext (Nat.zero_mod h) : (0 : Fin h) = ⟨0, h.pos⟩).symm, ite_eq_left rfl,
      smul_eq_mul, mul_one, sub_self]; exact dvd_zero (p : W)
  right_inv q := Quotient.inductionOn' q fun w ↦ by
    change Ideal.Quotient.mk (Ideal.span {(p : W)})
        ((w • basis p h W e 0).toFun ⟨0, h.pos⟩) = Ideal.Quotient.mk (Ideal.span {(p : W)}) w
    rw [smul_toFun, basis_toFun, (Fin.ext (Nat.zero_mod h) : (0 : Fin h) = ⟨0, h.pos⟩).symm,
      ite_eq_left rfl, smul_eq_mul, mul_one]

/-- `tangentQuotientLinearEquiv` sends the coset of $x$ to the residue class of $x_0$ mod $p$. -/
@[simp, grind =] theorem tangentQuotientLinearEquiv_mk (x : HondaDieudonneModule p h W e) :
    tangentQuotientLinearEquiv p h W e (Submodule.Quotient.mk x) =
      Ideal.Quotient.mk (Ideal.span {(p : W)}) (x.toFun ⟨0, h.pos⟩) := rfl

/-- The inverse of `tangentQuotientLinearEquiv` sends $\overline{w}$ to $\overline{w \cdot e_0}$. -/
@[simp, grind =] theorem tangentQuotientLinearEquiv_symm_mk (w : W) :
    (tangentQuotientLinearEquiv p h W e).symm (Ideal.Quotient.mk (Ideal.span {(p : W)}) w) =
      Submodule.Quotient.mk (w • basis p h W e 0) := rfl
end DieudonneStructure

section RankSeparation
variable (p : ℕ) {h₁ h₂ : ℕ+} (W : Type*) [CommRing W] [Nontrivial W] (e : W ≃+* W)

/-- Over any nontrivial commutative ring $W$, $D_{p, h_1}(W, e) \simeq_W D_{p, h_2}(W, e)$ iff
$h_1 = h_2$. -/
theorem nonempty_linearEquiv_iff :
    Nonempty (HondaDieudonneModule p h₁ W e ≃ₗ[W] HondaDieudonneModule p h₂ W e) ↔
      h₁ = h₂ := by
  refine ⟨fun ⟨f⟩ ↦ PNat.eq <|
    eq_of_fin_equiv W ((equivFun p h₁ W e).symm.trans (f.trans (equivFun p h₂ W e))), ?_⟩
  rintro rfl; exact ⟨LinearEquiv.refl W _⟩

/-- Over any nontrivial commutative ring $W$, $D_{p, h_1}(W, e)$ and $D_{p, h_2}(W, e)$ admit a
Dieudonné equivalence if and only if $h_1 = h_2$. -/
theorem nonempty_dieudonneEquiv_iff :
    Nonempty (DieudonneEquiv p e.toRingHom
      (HondaDieudonneModule p h₁ W e) (HondaDieudonneModule p h₂ W e)) ↔ h₁ = h₂ :=
  ⟨fun ⟨f⟩ ↦ (nonempty_linearEquiv_iff p W e).mp ⟨f.toLinearEquiv⟩,
    by rintro rfl; exact ⟨DieudonneEquiv.refl p e.toRingHom _⟩⟩

/-- Over any nontrivial commutative ring $W$, distinct ranks $h_1 \ne h_2$ yield no Dieudonné
equivalence between $D_{p, h_1}(W, e)$ and $D_{p, h_2}(W, e)$. -/
theorem isEmpty_dieudonneEquiv_of_ne (hne : h₁ ≠ h₂) :
    IsEmpty (DieudonneEquiv p e.toRingHom
      (HondaDieudonneModule p h₁ W e) (HondaDieudonneModule p h₂ W e)) :=
  not_nonempty_iff.mp fun hne' ↦ hne ((nonempty_dieudonneEquiv_iff p W e).mp hne')
end RankSeparation
end HondaDieudonneModule

/-! ### Separating witnesses for invariant submodules and non-fixed scalar action -/

/-- Over $W = \mathbb{Q} \times \mathbb{Q}$ with coordinate swap $\sigma(a, b) = (b, a)$ at $p = 1$
on $M = D_{1, 1}(W, \sigma)$, `(1, 0) • id` fails to commute with $\mathcal{F}$. -/
theorem DieudonneHom.exists_smul_not_commute_frob :
    let e : ℚ × ℚ ≃+* ℚ × ℚ := RingEquiv.prodComm
    let M := HondaDieudonneModule 1 1 (ℚ × ℚ) e
    let f := (DieudonneHom.id 1 e.toRingHom M).toLinearMap
    ∃ (w : ℚ × ℚ) (x : M),
      (w • f) (DieudonneModule.frob 1 (σ := e.toRingHom) x) ≠
        DieudonneModule.frob 1 (σ := e.toRingHom) ((w • f) x) := by
  refine ⟨((1 : ℚ), (0 : ℚ)), ⟨fun _ ↦ ((1 : ℚ), (1 : ℚ))⟩, fun hEq ↦ ?_⟩
  have hfst := congrArg Prod.fst (congrArg (fun z ↦ z.toFun ⟨0, Nat.one_pos⟩) hEq)
  change ((1 : ℚ) * 1 : ℚ) = 0 * 1 at hfst; norm_num at hfst

namespace Submodule
section Witnesses
variable (p : ℕ) (W : Type*) [CommRing W] [Nontrivial W] (e : W ≃+* W)

/-- Over any nontrivial commutative ring $W$, $D_{p, 1}(W, e) \times D_{p, 1}(W, e)$ contains a
proper nonzero $W$-submodule (`range inl`) that is a Dieudonné submodule. -/
theorem exists_proper_isDieudonneSubmodule :
    ∃ U : Submodule W (HondaDieudonneModule p 1 W e × HondaDieudonneModule p 1 W e),
      U ≠ ⊥ ∧ U ≠ ⊤ ∧ IsDieudonneSubmodule p e.toRingHom U := by
  let inlHom :=
    DieudonneHom.inl p e.toRingHom (HondaDieudonneModule p 1 W e) (HondaDieudonneModule p 1 W e)
  refine ⟨LinearMap.range inlHom.toLinearMap, fun hbot ↦ ?_, fun htop ↦ ?_,
    isDieudonneSubmodule_range inlHom⟩
  · have hmem : (HondaDieudonneModule.basis p 1 W e 0, 0) ∈ LinearMap.range inlHom.toLinearMap :=
      ⟨HondaDieudonneModule.basis p 1 W e 0, rfl⟩
    rw [hbot, mem_bot, Prod.mk_eq_zero] at hmem
    have h10 := congrArg (fun z ↦ z.toFun 0) hmem.1
    rw [HondaDieudonneModule.basis_toFun, ite_eq_left rfl, HondaDieudonneModule.zero_toFun] at h10
    exact one_ne_zero h10
  · rcases (htop.symm ▸ (trivial : ((0 : HondaDieudonneModule p 1 W e),
        HondaDieudonneModule.basis p 1 W e 0) ∈ ⊤)) with ⟨_, hx⟩
    have h01 : (0 : HondaDieudonneModule p 1 W e).toFun 0 =
        (HondaDieudonneModule.basis p 1 W e 0).toFun 0 := congrArg (fun z ↦ z.2.toFun 0) hx
    rw [HondaDieudonneModule.zero_toFun, HondaDieudonneModule.basis_toFun, ite_eq_left rfl] at h01
    exact zero_ne_one h01

/-- Over any nontrivial commutative ring $W$, $D_{p, 2}(W, e)$ contains a proper nonzero
$W$-submodule (`span {e_0}`) that is not a Dieudonné submodule. -/
theorem exists_proper_not_isDieudonneSubmodule :
    ∃ U : Submodule W (HondaDieudonneModule p 2 W e),
      U ≠ ⊥ ∧ U ≠ ⊤ ∧ ¬ IsDieudonneSubmodule p e.toRingHom U := by
  let e0 := HondaDieudonneModule.basis p 2 W e 0
  let e1 := HondaDieudonneModule.basis p 2 W e ⟨1, by decide⟩
  have hnot1 : ∀ {w : W}, w • e0 = e1 → False := fun {w} hw ↦ by
    have h1ne0 : (⟨1, by decide⟩ : Fin (2 : ℕ+)) ≠ 0 := by decide
    have h01 := congrArg (fun z ↦ z.toFun ⟨1, by decide⟩) hw; dsimp only [e0, e1] at h01
    rw [HondaDieudonneModule.smul_toFun, HondaDieudonneModule.basis_toFun, ite_eq_right h1ne0,
      smul_zero, HondaDieudonneModule.basis_toFun, ite_eq_left rfl] at h01
    exact zero_ne_one h01
  refine ⟨span W {e0}, fun hbot ↦ ?_, fun htop ↦ ?_, fun hinv ↦ ?_⟩
  · have he0 : e0 ∈ (⊥ : Submodule W _) := hbot ▸ subset_span (Set.mem_singleton e0)
    rw [mem_bot] at he0; have h10 := congrArg (fun z ↦ z.toFun 0) he0; dsimp only [e0] at h10
    rw [HondaDieudonneModule.basis_toFun, ite_eq_left rfl, HondaDieudonneModule.zero_toFun] at h10
    exact one_ne_zero h10
  · rcases mem_span_singleton.mp (htop.symm ▸ (trivial : e1 ∈ ⊤)) with ⟨_, hw⟩
    exact hnot1 hw
  · have hv := hinv.verschiebung_mem (subset_span (Set.mem_singleton e0))
    have hve0 : DieudonneModule.verschiebung p e.toRingHom e0 = e1 := by
      simpa [e0, e1] using (HondaDieudonneModule.verschiebung_iterate_basis_zero
        (p := p) (h := 2) (W := W) (e := e) (i := 1) (by decide))
    rcases mem_span_singleton.mp (hve0 ▸ hv) with ⟨_, hw⟩; exact hnot1 hw
end Witnesses
end Submodule
