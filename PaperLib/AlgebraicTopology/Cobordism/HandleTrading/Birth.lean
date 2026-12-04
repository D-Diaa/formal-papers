module

public import PaperLib.AlgebraicTopology.Cobordism.MorseComplex

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Cerf Elementary Birth and Chain/Boundary Rank Transitions

Building on `PaperLib.AlgebraicTopology.Cobordism.MorseComplex`, this module constructs Cerf
elementary birth (`ChainComplex.cerfBirth`) directly on Mathlib chain complexes
`ChainComplex (ModuleCat R) ℕ`, adjoining the canonical contractible two-index pair $D(k, 1)$ in
degrees $(k, k + 1)$ over any ring $R$, together with its canonical inclusion, projection,
chain-homotopy equivalence (`ChainComplex.cerfBirthHomotopyEquiv`), degreewise homology
isomorphisms (`ChainComplex.cerfBirthHomologyIso`), and exact chain-rank and boundary-rank
transitions over division rings.

## Main declarations

- `ChainComplex.cerfBirth`, `ChainComplex.cerfBirthIncl`, `ChainComplex.cerfBirthProj`,
  `ChainComplex.cerfBirthHomotopy`, `ChainComplex.cerfBirthHomotopyEquiv`,
  `ChainComplex.cerfBirthHomologyIso`: Cerf elementary birth complex at index $k$ over any ring $R$,
  with explicit deformation retraction and homology isomorphisms $H_i(\mathrm{Birth}_k(C)) \cong
  H_i(C)$.
- `ChainComplex.boundaryRank_shift_self_of_chainRank_shift`,
  `ChainComplex.boundaryRank_eq_of_chainRank_shift_of_ne`: general boundary-rank shift lemmas for
  Betti-preserving two-degree chain-rank perturbations over a division ring $K$.
- `ChainComplex.bettiNumber_cerfBirth`, `ChainComplex.chainRank_cerfBirth`,
  `ChainComplex.chainRank_cerfBirth_self`, `ChainComplex.chainRank_cerfBirth_succ`,
  `ChainComplex.chainRank_cerfBirth_of_ne`, `ChainComplex.boundaryRank_cerfBirth_self`,
  `ChainComplex.boundaryRank_cerfBirth_of_ne`: Betti invariance and exact chain-rank and
  boundary-rank transitions of Cerf elementary birth.
-/

@[expose] public section

section CerfElementaryBirth
open CategoryTheory
universe u
namespace ChainComplex

/-- Square-zero law $\partial_n \circ \partial_{n+1} = 0$ on `cerfBirth`. -/
lemma cerfBirth_sq (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ) (k n : ℕ) :
    ModuleCat.ofHom ((C.d (n + 2) (n + 1)).hom.prodMap
      ((twoIndexComplex R k 1).d (n + 2) (n + 1)).hom) ≫
      ModuleCat.ofHom ((C.d (n + 1) n).hom.prodMap
        ((twoIndexComplex R k 1).d (n + 1) n).hom) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x, y⟩
  have hx := DFunLike.congr_fun (congr_arg ModuleCat.Hom.hom (C.d_comp_d (n + 2) (n + 1) n)) x
  have hy := DFunLike.congr_fun
    (congr_arg ModuleCat.Hom.hom ((twoIndexComplex R k 1).d_comp_d (n + 2) (n + 1) n)) y
  simp only [ModuleCat.hom_comp, ModuleCat.hom_zero, LinearMap.comp_apply,
    LinearMap.zero_apply] at hx hy
  exact Prod.ext hx hy

/-- Cerf elementary birth on a chain complex $C$ in `ModuleCat R` at index $k$: the direct-sum chain
complex $C \oplus D(k, 1)$ adjoining a contractible canceling pair $R \xrightarrow{\mathrm{id}} R$
in degrees $(k + 1, k)$. -/
def cerfBirth (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ) (k : ℕ) :
    ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of
    (fun i ↦ ModuleCat.of R (C.X i × (twoIndexComplex R k 1).X i))
    (fun n ↦ ModuleCat.ofHom
      ((C.d (n + 1) n).hom.prodMap ((twoIndexComplex R k 1).d (n + 1) n).hom))
    (cerfBirth_sq R C k)

/-- Definitional unfolding of `cerfBirth` via `ChainComplex.of`. -/
lemma cerfBirth_def (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ) (k : ℕ) :
    cerfBirth R C k =
      ChainComplex.of
        (fun i ↦ ModuleCat.of R (C.X i × (twoIndexComplex R k 1).X i))
        (fun n ↦ ModuleCat.ofHom
          ((C.d (n + 1) n).hom.prodMap ((twoIndexComplex R k 1).d (n + 1) n).hom))
        (cerfBirth_sq R C k) := rfl

/-- Degree-$i$ chain module of `cerfBirth R C k` as the product $C_i \times D(k, 1)_i$. -/
@[grind =]
lemma cerfBirth_X (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ) (k i : ℕ) :
    (cerfBirth R C k).X i = ModuleCat.of R (C.X i × (twoIndexComplex R k 1).X i) := rfl

/-- Differential of `cerfBirth R C k` from degree $n + 1$ to $n$ as the product differential. -/
@[simp, grind =]
lemma cerfBirth_d_succ (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ) (k n : ℕ) :
    (cerfBirth R C k).d (n + 1) n =
      ModuleCat.ofHom ((C.d (n + 1) n).hom.prodMap ((twoIndexComplex R k 1).d (n + 1) n).hom) := by
  dsimp [cerfBirth]
  exact ChainComplex.of_d _ _ n

/-- `cerfBirth` preserves degreewise finite generation over any ring $R$. -/
instance instModuleFiniteCerfBirth (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (k i : ℕ) [Module.Finite R (C.X i)] :
    Module.Finite R ((cerfBirth R C k).X i) :=
  inferInstanceAs (Module.Finite R (C.X i × (twoIndexComplex R k 1).X i))

/-- First-factor inclusion commutes with the differentials of $C$ and `cerfBirth`. -/
lemma cerfBirthIncl_comm (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ) (k i j : ℕ)
    (hij : (ComplexShape.down ℕ).Rel i j) :
    ModuleCat.ofHom (LinearMap.inl R (C.X i) ((twoIndexComplex R k 1).X i)) ≫
      (cerfBirth R C k).d i j =
      C.d i j ≫ ModuleCat.ofHom (LinearMap.inl R (C.X j) ((twoIndexComplex R k 1).X j)) := by
  simp only [ComplexShape.down_Rel] at hij
  subst hij
  rw [cerfBirth_d_succ]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Prod.ext rfl (map_zero ((twoIndexComplex R k 1).d (j + 1) j).hom)

/-- Canonical first-factor chain inclusion $C \to \mathrm{Birth}_k(C)$. -/
def cerfBirthIncl (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ) (k : ℕ) :
    C ⟶ cerfBirth R C k where
  f i := ModuleCat.ofHom (LinearMap.inl R (C.X i) ((twoIndexComplex R k 1).X i))
  comm' := cerfBirthIncl_comm R C k

/-- Definitional unfolding of the first-factor chain inclusion `cerfBirthIncl`. -/
lemma cerfBirthIncl_def (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ) (k : ℕ) :
    cerfBirthIncl R C k =
      { f := fun i ↦ ModuleCat.ofHom (LinearMap.inl R (C.X i) ((twoIndexComplex R k 1).X i))
        comm' := cerfBirthIncl_comm R C k } := rfl

/-- Degree-$i$ component of `cerfBirthIncl` as the first-factor linear inclusion. -/
@[simp, grind =]
lemma cerfBirthIncl_f (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ) (k i : ℕ) :
    (cerfBirthIncl R C k).f i =
      ModuleCat.ofHom (LinearMap.inl R (C.X i) ((twoIndexComplex R k 1).X i)) := rfl

/-- First-factor projection commutes with the differentials of `cerfBirth` and $C$. -/
lemma cerfBirthProj_comm (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ) (k i j : ℕ)
    (hij : (ComplexShape.down ℕ).Rel i j) :
    ModuleCat.ofHom (LinearMap.fst R (C.X i) ((twoIndexComplex R k 1).X i)) ≫ C.d i j =
      (cerfBirth R C k).d i j ≫
        ModuleCat.ofHom (LinearMap.fst R (C.X j) ((twoIndexComplex R k 1).X j)) := by
  simp only [ComplexShape.down_Rel] at hij
  subst hij
  rw [cerfBirth_d_succ]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨x, y⟩
  rfl

/-- Canonical first-factor chain projection $\mathrm{Birth}_k(C) \to C$. -/
def cerfBirthProj (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ) (k : ℕ) :
    cerfBirth R C k ⟶ C where
  f i := ModuleCat.ofHom (LinearMap.fst R (C.X i) ((twoIndexComplex R k 1).X i))
  comm' := cerfBirthProj_comm R C k

/-- Definitional unfolding of the first-factor chain projection `cerfBirthProj`. -/
lemma cerfBirthProj_def (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ) (k : ℕ) :
    cerfBirthProj R C k =
      { f := fun i ↦ ModuleCat.ofHom (LinearMap.fst R (C.X i) ((twoIndexComplex R k 1).X i))
        comm' := cerfBirthProj_comm R C k } := rfl

/-- Degree-$i$ component of `cerfBirthProj` as the first-factor linear projection. -/
@[simp, grind =]
lemma cerfBirthProj_f (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ) (k i : ℕ) :
    (cerfBirthProj R C k).f i =
      ModuleCat.ofHom (LinearMap.fst R (C.X i) ((twoIndexComplex R k 1).X i)) := rfl

/-- Composing `cerfBirthIncl` followed by `cerfBirthProj` yields the identity chain map on $C$. -/
@[simp, grind =]
lemma cerfBirthIncl_comp_proj (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (k : ℕ) : cerfBirthIncl R C k ≫ cerfBirthProj R C k = 𝟙 C := by
  ext i x
  rfl

/-- Degree-$(i, j)$ homotopy component on `cerfBirth` acting as $0$ on $C$ and as the contracting
homotopy on `twoIndexComplex R k 1`. -/
noncomputable def cerfBirthHomotopyHom (R : Type u) [Ring R]
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (k i j : ℕ) :
    (cerfBirth R C k).X i ⟶ (cerfBirth R C k).X j :=
  ModuleCat.ofHom
    ((0 : C.X i →ₗ[R] C.X j).prodMap ((twoIndexContractingHomotopy R k 1).hom i j).hom)

/-- Definitional unfolding of `cerfBirthHomotopyHom`. -/
lemma cerfBirthHomotopyHom_def (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (k i j : ℕ) :
    cerfBirthHomotopyHom R C k i j =
      ModuleCat.ofHom
        ((0 : C.X i →ₗ[R] C.X j).prodMap ((twoIndexContractingHomotopy R k 1).hom i j).hom) := rfl

/-- Pointwise evaluation of `cerfBirthHomotopyHom` on a pair in $C_i \times D(k, 1)_i$. -/
@[simp, grind =]
lemma cerfBirthHomotopyHom_apply (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (k i j : ℕ) (p : C.X i × (twoIndexComplex R k 1).X i) :
    (cerfBirthHomotopyHom R C k i j).hom p =
      (0, ((twoIndexContractingHomotopy R k 1).hom i j).hom p.2) := rfl

/-- Explicit chain homotopy between $\mathrm{id}_{\mathrm{Birth}_k(C)}$ and
$\mathrm{cerfBirthProj} \circ \mathrm{cerfBirthIncl}$. -/
noncomputable def cerfBirthHomotopy (R : Type u) [Ring R]
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (k : ℕ) :
    Homotopy (𝟙 (cerfBirth R C k)) (cerfBirthProj R C k ≫ cerfBirthIncl R C k) where
  hom := cerfBirthHomotopyHom R C k
  zero i j hij := by
    have hz := (twoIndexContractingHomotopy R k 1).zero i j hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x, y⟩
    rw [cerfBirthHomotopyHom_apply, hz]
    rfl
  comm i := by
    have hcomm := (twoIndexContractingHomotopy R k 1).comm i
    cases i with
    | zero =>
      have hd1 : dNext 0 (cerfBirthHomotopyHom R C k) = 0 := dNext_eq_zero _ 0 (by simp)
      have hd2 : dNext 0 (twoIndexContractingHomotopy R k 1).hom = 0 := dNext_eq_zero _ 0 (by simp)
      rw [hd1, zero_add, prevD_eq _ (rfl : (ComplexShape.down ℕ).Rel 1 0),
        cerfBirthHomotopyHom_def, cerfBirth_d_succ, HomologicalComplex.comp_f,
        cerfBirthProj_f, cerfBirthIncl_f]
      rw [hd2, prevD_eq _ (rfl : (ComplexShape.down ℕ).Rel 1 0)] at hcomm
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro p
      have hy := DFunLike.congr_fun (congr_arg ModuleCat.Hom.hom hcomm) p.2
      simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f,
        zero_add, add_zero, ModuleCat.hom_id, ModuleCat.hom_comp, LinearMap.id_apply,
        LinearMap.comp_apply] at hy
      exact Prod.ext
        ((zero_add p.1).symm.trans (congrArg (· + p.1) (map_zero (C.d 1 0).hom).symm))
        (hy.trans (add_zero _).symm)
    | succ m =>
      rw [dNext_eq _ (rfl : (ComplexShape.down ℕ).Rel (m + 1) m),
        prevD_eq _ (rfl : (ComplexShape.down ℕ).Rel (m + 2) (m + 1)),
        cerfBirthHomotopyHom_def, cerfBirthHomotopyHom_def, cerfBirth_d_succ, cerfBirth_d_succ,
        HomologicalComplex.comp_f, cerfBirthProj_f, cerfBirthIncl_f]
      rw [dNext_eq _ (rfl : (ComplexShape.down ℕ).Rel (m + 1) m),
        prevD_eq _ (rfl : (ComplexShape.down ℕ).Rel (m + 2) (m + 1))] at hcomm
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro p
      have hy := DFunLike.congr_fun (congr_arg ModuleCat.Hom.hom hcomm) p.2
      simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f, add_zero,
        ModuleCat.hom_id, ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.id_apply,
        LinearMap.add_apply, LinearMap.comp_apply] at hy
      exact Prod.ext
        ((zero_add p.1).symm.trans (congrArg (· + p.1)
          ((add_zero (0 : C.X (m + 1))).symm.trans
            (congrArg ((0 : C.X (m + 1)) + ·) (map_zero (C.d (m + 2) (m + 1)).hom).symm))))
        (hy.trans (add_zero _).symm)

/-- The $(i, j)$-component of `cerfBirthHomotopy` is `cerfBirthHomotopyHom`. -/
@[simp, grind =]
lemma cerfBirthHomotopy_hom (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (k i j : ℕ) : (cerfBirthHomotopy R C k).hom i j = cerfBirthHomotopyHom R C k i j := rfl

/-- Canonical chain-homotopy equivalence $\mathrm{Birth}_k(C) \simeq C$ given by first-factor
projection and inclusion. -/
noncomputable def cerfBirthHomotopyEquiv (R : Type u) [Ring R]
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (k : ℕ) :
    HomotopyEquiv (cerfBirth R C k) C where
  hom := cerfBirthProj R C k
  inv := cerfBirthIncl R C k
  homotopyHomInvId := (cerfBirthHomotopy R C k).symm
  homotopyInvHomId := Homotopy.ofEq (cerfBirthIncl_comp_proj R C k)

/-- Definitional unfolding of `cerfBirthHomotopyEquiv`. -/
lemma cerfBirthHomotopyEquiv_def (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (k : ℕ) :
    cerfBirthHomotopyEquiv R C k =
      { hom := cerfBirthProj R C k
        inv := cerfBirthIncl R C k
        homotopyHomInvId := (cerfBirthHomotopy R C k).symm
        homotopyInvHomId := Homotopy.ofEq (cerfBirthIncl_comp_proj R C k) } := rfl

/-- Forward chain map of `cerfBirthHomotopyEquiv` is `cerfBirthProj`. -/
@[simp, grind =]
lemma cerfBirthHomotopyEquiv_hom (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (k : ℕ) : (cerfBirthHomotopyEquiv R C k).hom = cerfBirthProj R C k := rfl

/-- Inverse chain map of `cerfBirthHomotopyEquiv` is `cerfBirthIncl`. -/
@[simp, grind =]
lemma cerfBirthHomotopyEquiv_inv (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (k : ℕ) : (cerfBirthHomotopyEquiv R C k).inv = cerfBirthIncl R C k := rfl

/-- Canonical homology isomorphism $H_i(\mathrm{Birth}_k(C)) \cong H_i(C)$ in every degree
$i \in \mathbb{N}$ over any ring $R$. -/
noncomputable def cerfBirthHomologyIso (R : Type u) [Ring R]
    (C : ChainComplex (ModuleCat.{u} R) ℕ) (k i : ℕ) :
    (cerfBirth R C k).homology i ≅ C.homology i :=
  (cerfBirthHomotopyEquiv R C k).toHomologyIso i

/-- Definitional unfolding of `cerfBirthHomologyIso`. -/
lemma cerfBirthHomologyIso_def (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (k i : ℕ) : cerfBirthHomologyIso R C k i = (cerfBirthHomotopyEquiv R C k).toHomologyIso i :=
  rfl

/-- Forward homology map of `cerfBirthHomologyIso` is induced by `cerfBirthProj`. -/
@[simp, grind =]
lemma cerfBirthHomologyIso_hom (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (k i : ℕ) :
    (cerfBirthHomologyIso R C k i).hom = HomologicalComplex.homologyMap (cerfBirthProj R C k) i :=
  rfl

/-- Inverse homology map of `cerfBirthHomologyIso` is induced by `cerfBirthIncl`. -/
@[simp, grind =]
lemma cerfBirthHomologyIso_inv (R : Type u) [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (k i : ℕ) :
    (cerfBirthHomologyIso R C k i).inv = HomologicalComplex.homologyMap (cerfBirthIncl R C k) i :=
  rfl

/-- Cerf elementary birth preserves Betti numbers in every degree over any ring $R$. -/
@[simp, grind =]
theorem bettiNumber_cerfBirth {R : Type u} [Ring R] (C : ChainComplex (ModuleCat.{u} R) ℕ)
    (k i : ℕ) : bettiNumber R (cerfBirth R C k) i = bettiNumber R C i :=
  bettiNumber_eq_of_homotopyEquiv (cerfBirthHomotopyEquiv R C k) i

end ChainComplex
end CerfElementaryBirth

section CerfBirthRanks
open CategoryTheory
universe u
namespace ChainComplex

/-- If two degreewise finite-dimensional chain complexes over a division ring $K$ have identical
Betti numbers and identical chain ranks outside $\{k, k + 1\}$ with $c_k(D) = c_k(C) + \delta$,
then $q_k(D) = q_k(C) + \delta$. -/
theorem boundaryRank_shift_self_of_chainRank_shift {K : Type u} [DivisionRing K]
    {C D : ChainComplex (ModuleCat.{u} K) ℕ} [∀ j, Module.Finite K (C.X j)]
    [∀ j, Module.Finite K (D.X j)] {k : ℕ} {δ : ℤ}
    (hb : ∀ x, bettiNumber K D x = bettiNumber K C x)
    (hck : (chainRank K D k : ℤ) = (chainRank K C k : ℤ) + δ)
    (hcne : ∀ x, x ≠ k → x ≠ k + 1 → chainRank K D x = chainRank K C x) :
    (boundaryRank K D k : ℤ) = (boundaryRank K C k : ℤ) + δ := by
  have h1 := alternating_boundaryRank_eq D k
  have h2 := alternating_boundaryRank_eq C k
  rw [Finset.sum_range_succ] at h1 h2
  have hsum : ∑ x ∈ Finset.range k,
      (-1 : ℤ) ^ (k - x) * ((chainRank K D x : ℤ) - (bettiNumber K D x : ℤ)) =
      ∑ x ∈ Finset.range k,
        (-1 : ℤ) ^ (k - x) * ((chainRank K C x : ℤ) - (bettiNumber K C x : ℤ)) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxk : x < k := Finset.mem_range.mp hx
    rw [hcne x (by omega) (by omega), hb x]
  rw [hsum, hck, hb k, Nat.sub_self, pow_zero, one_mul] at h1
  rw [Nat.sub_self, pow_zero, one_mul] at h2
  omega

/-- If two degreewise finite-dimensional chain complexes over a division ring $K$ have identical
Betti numbers, chain ranks shifted by $\delta$ in degrees $k$ and $k + 1$, and identical chain
ranks elsewhere, then $q_i(D) = q_i(C)$ for every $i \neq k$. -/
theorem boundaryRank_eq_of_chainRank_shift_of_ne {K : Type u} [DivisionRing K]
    {C D : ChainComplex (ModuleCat.{u} K) ℕ} [∀ j, Module.Finite K (C.X j)]
    [∀ j, Module.Finite K (D.X j)] {k i : ℕ} {δ : ℤ}
    (hb : ∀ x, bettiNumber K D x = bettiNumber K C x)
    (hck : (chainRank K D k : ℤ) = (chainRank K C k : ℤ) + δ)
    (hck1 : (chainRank K D (k + 1) : ℤ) = (chainRank K C (k + 1) : ℤ) + δ)
    (hcne : ∀ x, x ≠ k → x ≠ k + 1 → chainRank K D x = chainRank K C x)
    (hik : i ≠ k) :
    boundaryRank K D i = boundaryRank K C i := by
  have h1 := alternating_boundaryRank_eq D i
  have h2 := alternating_boundaryRank_eq C i
  rcases lt_trichotomy i k with hlt | rfl | hgt
  · have hsum : ∑ x ∈ Finset.range (i + 1),
        (-1 : ℤ) ^ (i - x) * ((chainRank K D x : ℤ) - (bettiNumber K D x : ℤ)) =
        ∑ x ∈ Finset.range (i + 1),
          (-1 : ℤ) ^ (i - x) * ((chainRank K C x : ℤ) - (bettiNumber K C x : ℤ)) := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxi : x ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      rw [hcne x (by omega) (by omega), hb x]
    rw [hsum] at h1
    omega
  · exact absurd rfl hik
  · have hk_mem : k ∈ Finset.range (i + 1) := Finset.mem_range.mpr (by omega)
    have hk1_mem : k + 1 ∈ (Finset.range (i + 1)).erase k :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have hdiff : ∑ x ∈ Finset.range (i + 1),
        ((-1 : ℤ) ^ (i - x) * ((chainRank K D x : ℤ) - (bettiNumber K D x : ℤ)) -
          (-1 : ℤ) ^ (i - x) * ((chainRank K C x : ℤ) - (bettiNumber K C x : ℤ))) = 0 := by
      rw [← Finset.add_sum_erase _ _ hk_mem, ← Finset.add_sum_erase _ _ hk1_mem]
      have hrest : ∑ x ∈ ((Finset.range (i + 1)).erase k).erase (k + 1),
          ((-1 : ℤ) ^ (i - x) * ((chainRank K D x : ℤ) - (bettiNumber K D x : ℤ)) -
            (-1 : ℤ) ^ (i - x) * ((chainRank K C x : ℤ) - (bettiNumber K C x : ℤ))) = 0 := by
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        simp only [Finset.mem_erase, Finset.mem_range] at hx
        rw [hcne x hx.2.1 hx.1, hb x, sub_self]
      rw [hrest, add_zero, hck, hck1, hb k, hb (k + 1)]
      have hexp : i - k = (i - (k + 1)) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [Finset.sum_sub_distrib, h1, h2] at hdiff
    omega

section DivisionRing
variable {K : Type u} [DivisionRing K]

/-- Chain rank of `cerfBirth` in arbitrary degree $i$ over a division ring $K$:
$c_i(\mathrm{Birth}_k(C)) = c_i(C) + \mathrm{twoIndexMultiplicity}(k, 1, i)$. -/
theorem chainRank_cerfBirth (C : ChainComplex (ModuleCat.{u} K) ℕ) (k i : ℕ)
    [Module.Finite K (C.X i)] :
    chainRank K (cerfBirth K C k) i = chainRank K C i + twoIndexMultiplicity k 1 i := by
  rw [chainRank_def, cerfBirth_X]
  change Module.finrank K (C.X i × (twoIndexComplex K k 1).X i) = _
  rw [Module.finrank_prod, ← chainRank_def, ← chainRank_def, chainRank_twoIndexComplex]

/-- Cerf elementary birth at index $k$ increments $c_k(C)$ by $1$. -/
@[simp, grind =]
theorem chainRank_cerfBirth_self (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    [Module.Finite K (C.X k)] :
    chainRank K (cerfBirth K C k) k = chainRank K C k + 1 := by
  rw [chainRank_cerfBirth, twoIndexMultiplicity_self]

/-- Cerf elementary birth at index $k$ increments $c_{k+1}(C)$ by $1$. -/
@[simp, grind =]
theorem chainRank_cerfBirth_succ (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ)
    [Module.Finite K (C.X (k + 1))] :
    chainRank K (cerfBirth K C k) (k + 1) = chainRank K C (k + 1) + 1 := by
  rw [chainRank_cerfBirth, twoIndexMultiplicity_succ]

/-- Outside degrees $k$ and $k + 1$, Cerf elementary birth leaves $c_i(C)$ unchanged. -/
@[simp, grind =]
theorem chainRank_cerfBirth_of_ne (C : ChainComplex (ModuleCat.{u} K) ℕ) (k : ℕ) {i : ℕ}
    [Module.Finite K (C.X i)] (hik : i ≠ k) (hik1 : i ≠ k + 1) :
    chainRank K (cerfBirth K C k) i = chainRank K C i := by
  rw [chainRank_cerfBirth, twoIndexMultiplicity_of_ne k 1 hik hik1, add_zero]

/-- Cerf elementary birth at index $k$ increments the degree-$k$ boundary rank $q_k(C)$ by $1$. -/
@[simp, grind =]
theorem boundaryRank_cerfBirth_self (C : ChainComplex (ModuleCat.{u} K) ℕ)
    [∀ j, Module.Finite K (C.X j)] (k : ℕ) :
    boundaryRank K (cerfBirth K C k) k = boundaryRank K C k + 1 := by
  have h := boundaryRank_shift_self_of_chainRank_shift (D := cerfBirth K C k) (C := C) (k := k)
    (δ := 1) (bettiNumber_cerfBirth C k)
    (by exact_mod_cast chainRank_cerfBirth_self C k)
    (fun _ hx0 hx1 ↦ chainRank_cerfBirth_of_ne C k hx0 hx1)
  omega

/-- Outside index $k$, Cerf elementary birth leaves every boundary rank $q_i(C)$ unchanged. -/
@[simp, grind =]
theorem boundaryRank_cerfBirth_of_ne (C : ChainComplex (ModuleCat.{u} K) ℕ)
    [∀ j, Module.Finite K (C.X j)] (k : ℕ) {i : ℕ} (hik : i ≠ k) :
    boundaryRank K (cerfBirth K C k) i = boundaryRank K C i :=
  boundaryRank_eq_of_chainRank_shift_of_ne (D := cerfBirth K C k) (C := C) (k := k) (δ := 1)
    (bettiNumber_cerfBirth C k)
    (by exact_mod_cast chainRank_cerfBirth_self C k)
    (by exact_mod_cast chainRank_cerfBirth_succ C k)
    (fun _ hx0 hx1 ↦ chainRank_cerfBirth_of_ne C k hx0 hx1) hik

end DivisionRing
end ChainComplex
end CerfBirthRanks
