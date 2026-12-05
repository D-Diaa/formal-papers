module

public import PaperLib.RepresentationTheory.HeckeAlgebra.QuiverHecke.Presentation

/-!
# Rouquier's Polynomial Representation and Faithfulness of the Dot Subalgebra

Rouquier's polynomial representation of `PaperLib.QuiverHeckeAlgebra R Q n` on
`(Fin n → I) → MvPolynomial (Fin n) R`, faithfulness of the polynomial dot maps, non-vanishing of
weight idempotents, and non-centrality of mixed-residue weight idempotents.

## Main definitions

* `PaperLib.QuiverHeckeAlgebra.polyEndE`, `PaperLib.QuiverHeckeAlgebra.polyEndMul`,
  `PaperLib.QuiverHeckeAlgebra.polyEndY`, `PaperLib.QuiverHeckeAlgebra.polyEndPsi`
* `PaperLib.QuiverHeckeAlgebra.polyRep`
* `PaperLib.QuiverHeckeAlgebra.dotSubalgebra`, `PaperLib.QuiverHeckeAlgebra.dotAlgHom`,
  `PaperLib.QuiverHeckeAlgebra.dotSectorMap`

## Main results

* `PaperLib.QuiverHeckeAlgebra.polyEndPsi_single`
* `PaperLib.QuiverHeckeAlgebra.polyRep_e`, `PaperLib.QuiverHeckeAlgebra.polyRep_y`,
  `PaperLib.QuiverHeckeAlgebra.polyRep_psi`, `PaperLib.QuiverHeckeAlgebra.polyRep_unique`,
  `PaperLib.QuiverHeckeAlgebra.existsUnique_polyRep`
* `PaperLib.QuiverHeckeAlgebra.polyRep_dotAlgHom`,
  `PaperLib.QuiverHeckeAlgebra.polyRep_dotSectorMap_single_one`,
  `PaperLib.QuiverHeckeAlgebra.dotSectorMap_injective`,
  `PaperLib.QuiverHeckeAlgebra.dotAlgHom_injective`
* `PaperLib.QuiverHeckeAlgebra.e_ne_zero`, `PaperLib.QuiverHeckeAlgebra.not_commute_psi_e_of_ne`,
  `PaperLib.QuiverHeckeAlgebra.e_notMem_center_of_ne`,
  `PaperLib.QuiverHeckeAlgebra.e_typeA2_ne_zero`,
  `PaperLib.QuiverHeckeAlgebra.not_commute_psi_e_typeA2`,
  `PaperLib.QuiverHeckeAlgebra.psi_sq_mul_e_typeA2_ne_zero`

## References

* Mikhail Khovanov and Aaron D. Lauda, *A diagrammatic approach to categorification of quantum
  groups I*, Represent. Theory 13 (2009), 309–347, `doi:10.1090/s1088-4165-09-00346-x`.
* Mikhail Khovanov and Aaron D. Lauda, *A diagrammatic approach to categorification of quantum
  groups II*, Trans. Amer. Math. Soc. 363 (2011), no. 5, 2685–2700,
  `doi:10.1090/s0002-9947-2010-05210-9`.
* Raphaël Rouquier, *2-Kac–Moody algebras*, 2008, `doi:10.48550/arxiv.0812.5023`.
* Raphaël Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, Algebra Colloq. 19 (2012),
  no. 2, 359–410, `doi:10.1142/s1005386712000247`.

## Tags

quiver Hecke algebra, Khovanov–Lauda–Rouquier algebra, polynomial representation, dot subalgebra
-/

public section

open scoped IsMulCommutative
open TauCeti.BraidGroup

namespace PaperLib.QuiverHeckeAlgebra

section PolyEndSemiring

variable (R : Type*) [CommSemiring R]

/-- Weight-projection `R`-linear endomorphism `E(j)` on `(Fin n → I) → MvPolynomial (Fin n) R`. -/
@[expose] noncomputable def polyEndE {I : Type*} [DecidableEq I] {n : ℕ} (j : Fin n → I) :
    Module.End R ((Fin n → I) → MvPolynomial (Fin n) R) where
  toFun v i := if i = j then v i else 0
  map_add' u v := funext fun i ↦ by simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c v := funext fun i ↦ by simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

/-- Definitional unfolding of `polyEndE R j`. -/
lemma polyEndE_def {I : Type*} [DecidableEq I] {n : ℕ} (j : Fin n → I) :
    polyEndE R j = ⟨⟨fun v i ↦ if i = j then v i else 0, (polyEndE R j).map_add'⟩,
      (polyEndE R j).map_smul'⟩ := (rfl)

/-- Coordinate evaluation of `polyEndE R j v` at a residue word `i`. -/
@[simp, grind =] lemma polyEndE_apply {I : Type*} [DecidableEq I] {n : ℕ} (j : Fin n → I)
    (v : (Fin n → I) → MvPolynomial (Fin n) R) (i : Fin n → I) :
    polyEndE R j v i = if i = j then v i else 0 := (rfl)

/-- `polyEndE R j v` equals the single-sector vector `Pi.single j (v j)`. -/
lemma polyEndE_apply_eq_single {I : Type*} [DecidableEq I] {n : ℕ} (j : Fin n → I)
    (v : (Fin n → I) → MvPolynomial (Fin n) R) : polyEndE R j v = Pi.single j (v j) :=
  funext fun i ↦ by rw [polyEndE_apply, Pi.single_apply]; split_ifs with h <;> simp [h]

/-- Action of `polyEndE R j` on a single weight-sector summand `Pi.single i f`. -/
@[simp, grind =] theorem polyEndE_single {I : Type*} [DecidableEq I] {n : ℕ} (j i : Fin n → I)
    (f : MvPolynomial (Fin n) R) :
    polyEndE R j (Pi.single i f) = if i = j then Pi.single i f else 0 := by
  funext k; simp only [polyEndE_apply, Pi.single_apply]
  by_cases hij : i = j <;> split_ifs <;> simp_all

/-- Componentwise polynomial multiplication `R`-algebra homomorphism into
`Module.End R ((Fin n → I) → MvPolynomial (Fin n) R)`. -/
@[expose] noncomputable def polyEndMul (I : Type*) (n : ℕ) :
    MvPolynomial (Fin n) R →ₐ[R] Module.End R ((Fin n → I) → MvPolynomial (Fin n) R) where
  toFun g := ⟨⟨fun v j ↦ g * v j, fun u v ↦ funext fun j ↦ mul_add g (u j) (v j)⟩,
    fun c v ↦ funext fun j ↦ mul_smul_comm c g (v j)⟩
  map_one' := LinearMap.ext fun v ↦ funext fun j ↦ one_mul (v j)
  map_mul' f g := LinearMap.ext fun v ↦ funext fun j ↦ mul_assoc f g (v j)
  map_zero' := LinearMap.ext fun v ↦ funext fun j ↦ zero_mul (v j)
  map_add' f g := LinearMap.ext fun v ↦ funext fun j ↦ add_mul f g (v j)
  commutes' c := LinearMap.ext fun v ↦ funext fun j ↦ by
    change MvPolynomial.C c * v j = c • v j; rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- Definitional unfolding of `polyEndMul R I n`. -/
lemma polyEndMul_def (I : Type*) (n : ℕ) :
    polyEndMul R I n =
      ⟨⟨⟨⟨fun g ↦ ⟨⟨fun v j ↦ g * v j, fun u v ↦ funext fun j ↦ mul_add g (u j) (v j)⟩,
          fun c v ↦ funext fun j ↦ mul_smul_comm c g (v j)⟩,
        (polyEndMul R I n).map_one'⟩, (polyEndMul R I n).map_mul'⟩,
        (polyEndMul R I n).map_zero', (polyEndMul R I n).map_add'⟩,
        (polyEndMul R I n).commutes'⟩ := (rfl)

/-- Coordinate evaluation of `polyEndMul R I n g v` at a residue word `j`. -/
@[simp, grind =] lemma polyEndMul_apply {I : Type*} {n : ℕ} (g : MvPolynomial (Fin n) R)
    (v : (Fin n → I) → MvPolynomial (Fin n) R) (j : Fin n → I) :
    polyEndMul R I n g v j = g * v j := (rfl)

/-- Action of `polyEndMul R I n g` on a single weight-sector summand `Pi.single i f`. -/
@[simp, grind =] lemma polyEndMul_single {I : Type*} [DecidableEq I] {n : ℕ}
    (g : MvPolynomial (Fin n) R) (i : Fin n → I) (f : MvPolynomial (Fin n) R) :
    polyEndMul R I n g (Pi.single i f) = Pi.single i (g * f) := by
  funext j; simp only [polyEndMul_apply, Pi.single_apply]; split_ifs <;> simp

/-- Polynomial dot `R`-linear endomorphism `Y_k` on `(Fin n → I) → MvPolynomial (Fin n) R`, acting
componentwise by multiplication by `MvPolynomial.X k`. -/
noncomputable def polyEndY {I : Type*} {n : ℕ} (k : Fin n) :
    Module.End R ((Fin n → I) → MvPolynomial (Fin n) R) :=
  polyEndMul R I n (MvPolynomial.X k)

/-- Definitional unfolding of `polyEndY R k`. -/
lemma polyEndY_def {I : Type*} {n : ℕ} (k : Fin n) :
    polyEndY R (I := I) k = polyEndMul R I n (MvPolynomial.X k) := (rfl)

/-- Coordinate evaluation of `polyEndY R k v` at a residue word `i`. -/
@[simp, grind =] lemma polyEndY_apply {I : Type*} {n : ℕ} (k : Fin n)
    (v : (Fin n → I) → MvPolynomial (Fin n) R) (i : Fin n → I) :
    polyEndY R k v i = MvPolynomial.X k * v i := (rfl)

/-- Action of `polyEndY R k` on a single weight-sector summand `Pi.single i f`. -/
@[simp, grind =] theorem polyEndY_single {I : Type*} [DecidableEq I] {n : ℕ} (k : Fin n)
    (i : Fin n → I) (f : MvPolynomial (Fin n) R) :
    polyEndY R k (Pi.single i f) = Pi.single i (MvPolynomial.X k * f) :=
  polyEndMul_single R (MvPolynomial.X k) i f

/-- Completeness relation `∑ i, polyEndE R i = 1` on `(Fin n → I) → MvPolynomial (Fin n) R`. -/
theorem polyEndE_sum {I : Type*} [Fintype I] [DecidableEq I] (n : ℕ) :
    (∑ i : Fin n → I, polyEndE R i) = 1 := LinearMap.ext fun v ↦ funext fun j ↦ by simp

/-- Idempotency and orthogonality `polyEndE R i * polyEndE R j = δ_{i, j} polyEndE R i`. -/
theorem polyEndE_mul_polyEndE {I : Type*} [DecidableEq I] {n : ℕ} (i j : Fin n → I) :
    polyEndE R i * polyEndE R j = if i = j then polyEndE R i else 0 :=
  LinearMap.ext fun v ↦ funext fun k ↦ by
    simp only [mul_apply_eq_comp, polyEndE_apply]
    by_cases hij : i = j <;> split_ifs <;> simp_all

/-- Commutation `polyEndY R k * polyEndE R i = polyEndE R i * polyEndY R k`. -/
theorem polyEndY_mul_polyEndE {I : Type*} [DecidableEq I] {n : ℕ} (k : Fin n) (i : Fin n → I) :
    polyEndY R k * polyEndE R i = polyEndE R i * polyEndY R k :=
  LinearMap.ext fun v ↦ funext fun j ↦ by
    simp only [mul_apply_eq_comp, polyEndY_apply, polyEndE_apply]; split_ifs <;> simp

/-- Dot commutation `polyEndY R k * polyEndY R l = polyEndY R l * polyEndY R k`. -/
theorem polyEndY_mul_polyEndY {I : Type*} {n : ℕ} (k l : Fin n) :
    polyEndY R (I := I) k * polyEndY R l = polyEndY R l * polyEndY R k :=
  LinearMap.ext fun v ↦ funext fun j ↦ by simp [mul_apply_eq_comp, polyEndY_apply, mul_left_comm]

end PolyEndSemiring

section PolyEndPsiAndRelations

open PaperLib.QuiverHecke

variable (R : Type*) [CommRing R] {I : Type*} [LinearOrder I]
  (Q : Matrix I I (MvPolynomial (Fin 2) R)) {n : ℕ}

/-- Rouquier's crossing `R`-linear endomorphism `Ψ_r` on `(Fin n → I) → MvPolynomial (Fin n) R`
with respect to a linear order on `I` and parameter matrix `Q`. -/
@[expose] noncomputable def polyEndPsi (r : Fin (n - 1)) :
    Module.End R ((Fin n → I) → MvPolynomial (Fin n) R) where
  toFun v j :=
    if j (strand r) = j (strandSucc r) then -PaperLib.MvPolynomial.adjDividedDiff R r (v j)
    else if j (strandSucc r) < j (strand r) then
      MvPolynomial.rename (transposition r) (v (permAct (transposition r) j))
    else
      evalPair (MvPolynomial.X (strand r)) (MvPolynomial.X (strandSucc r))
        (Q (j (strand r)) (j (strandSucc r))) *
        MvPolynomial.rename (transposition r) (v (permAct (transposition r) j))
  map_add' u v := funext fun j ↦ by
    simp only [Pi.add_apply]; split_ifs <;> simp only [map_add, mul_add]; abel
  map_smul' c v := funext fun j ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

/-- Definitional unfolding of `polyEndPsi R Q r`. -/
lemma polyEndPsi_def (r : Fin (n - 1)) :
    polyEndPsi R Q r = ⟨⟨fun v j ↦
      if j (strand r) = j (strandSucc r) then -PaperLib.MvPolynomial.adjDividedDiff R r (v j)
      else if j (strandSucc r) < j (strand r) then
        MvPolynomial.rename (transposition r) (v (permAct (transposition r) j))
      else evalPair (MvPolynomial.X (strand r)) (MvPolynomial.X (strandSucc r))
          (Q (j (strand r)) (j (strandSucc r))) *
          MvPolynomial.rename (transposition r) (v (permAct (transposition r) j)),
      (polyEndPsi R Q r).map_add'⟩, (polyEndPsi R Q r).map_smul'⟩ := (rfl)

/-- Coordinate evaluation of `polyEndPsi R Q r v` at a residue word `j`. -/
@[simp, grind =] lemma polyEndPsi_apply (r : Fin (n - 1))
    (v : (Fin n → I) → MvPolynomial (Fin n) R) (j : Fin n → I) :
    polyEndPsi R Q r v j =
      if j (strand r) = j (strandSucc r) then -PaperLib.MvPolynomial.adjDividedDiff R r (v j)
      else if j (strandSucc r) < j (strand r) then
        MvPolynomial.rename (transposition r) (v (permAct (transposition r) j))
      else
        evalPair (MvPolynomial.X (strand r)) (MvPolynomial.X (strandSucc r))
          (Q (j (strand r)) (j (strandSucc r))) *
          MvPolynomial.rename (transposition r) (v (permAct (transposition r) j)) := (rfl)

/-- Three-branch formula for `polyEndPsi R Q r` on a weight-sector summand `Pi.single i f`. -/
@[simp, grind =] theorem polyEndPsi_single (r : Fin (n - 1)) (i : Fin n → I)
    (f : MvPolynomial (Fin n) R) :
    polyEndPsi R Q r (Pi.single i f) =
      if i (strand r) = i (strandSucc r) then
        Pi.single i (-PaperLib.MvPolynomial.adjDividedDiff R r f)
      else if i (strand r) < i (strandSucc r) then
        Pi.single (permAct (transposition r) i) (MvPolynomial.rename (transposition r) f)
      else
        Pi.single (permAct (transposition r) i)
          (evalPair (MvPolynomial.X (strand r)) (MvPolynomial.X (strandSucc r))
            (Q (i (strandSucc r)) (i (strand r))) * MvPolynomial.rename (transposition r) f) := by
  funext j
  have hswap_eq : (permAct (transposition r) j = i) ↔ j = permAct (transposition r) i :=
    ⟨fun h ↦ by rw [← h, permAct_transposition_self],
      fun h ↦ by rw [h, permAct_transposition_self]⟩
  by_cases heq : i (strand r) = i (strandSucc r)
  · have hfix : permAct (transposition r) i = i :=
      transposition_eq_swap r ▸ permAct_swap_eq_self heq
    simp only [heq, ↓reduceIte, polyEndPsi_apply]
    by_cases hji : j = i
    · subst hji; simp [heq]
    · simp only [Pi.single_eq_of_ne hji,
        Pi.single_eq_of_ne (fun h ↦ hji ((hswap_eq.mp h).trans hfix)),
        map_zero, neg_zero, mul_zero]; split_ifs <;> rfl
  · simp only [heq, ↓reduceIte, polyEndPsi_apply]
    by_cases hji' : j = permAct (transposition r) i
    · subst hji'
      simp only [permAct_transposition_apply, transposition_apply_strand,
        transposition_apply_strandSucc, Ne.symm heq, ↓reduceIte, permAct_transposition_self,
        Pi.single_eq_same]; split_ifs <;> simp
    · by_cases hjeq : j (strand r) = j (strandSucc r)
      · simp only [hjeq, ↓reduceIte, Pi.single_eq_of_ne (fun h : j = i ↦ heq (h ▸ hjeq)),
          map_zero, neg_zero]; split_ifs <;> simp [Pi.single_eq_of_ne hji']
      · simp only [hjeq, ↓reduceIte, Pi.single_eq_of_ne (mt hswap_eq.mp hji'), map_zero, mul_zero]
        split_ifs <;> simp [Pi.single_eq_of_ne hji']

/-- Same-residue crossing action `Ψ_r(f · 1_i) = -∂_r(f) · 1_i` when `i_r = i_{r+1}`. -/
@[grind =] theorem polyEndPsi_single_of_eq (r : Fin (n - 1)) {i : Fin n → I}
    (h : i (strand r) = i (strandSucc r)) (f : MvPolynomial (Fin n) R) :
    polyEndPsi R Q r (Pi.single i f) =
      Pi.single i (-PaperLib.MvPolynomial.adjDividedDiff R r f) := by
  simp [polyEndPsi_single, h]

/-- Increasing crossing action `Ψ_r(f · 1_i) = s_r(f) · 1_{s_r · i}` when `i_r < i_{r+1}`. -/
@[grind =] theorem polyEndPsi_single_of_lt (r : Fin (n - 1)) {i : Fin n → I}
    (h : i (strand r) < i (strandSucc r)) (f : MvPolynomial (Fin n) R) :
    polyEndPsi R Q r (Pi.single i f) =
      Pi.single (permAct (transposition r) i) (MvPolynomial.rename (transposition r) f) := by
  simp [polyEndPsi_single, h.ne, h]

/-- Decreasing crossing action when `i_{r+1} < i_r`. -/
@[grind =] theorem polyEndPsi_single_of_gt (r : Fin (n - 1)) {i : Fin n → I}
    (h : i (strandSucc r) < i (strand r)) (f : MvPolynomial (Fin n) R) :
    polyEndPsi R Q r (Pi.single i f) =
      Pi.single (permAct (transposition r) i)
        (evalPair (MvPolynomial.X (strand r)) (MvPolynomial.X (strandSucc r))
          (Q (i (strandSucc r)) (i (strand r))) * MvPolynomial.rename (transposition r) f) := by
  simp [polyEndPsi_single, h.ne', not_lt_of_gt h]

private lemma polyEndPsi_apply_congr (r : Fin (n - 1))
    {u v : (Fin n → I) → MvPolynomial (Fin n) R} {j : Fin n → I} (hj : u j = v j)
    (hj' : u (permAct (transposition r) j) = v (permAct (transposition r) j)) :
    polyEndPsi R Q r u j = polyEndPsi R Q r v j := by
  rw [polyEndPsi_apply, polyEndPsi_apply, hj, hj']

private lemma rename_perm_self {σ : Type*} {π : Equiv.Perm σ} (hπ : π * π = 1)
    (f : MvPolynomial σ R) : MvPolynomial.rename π (MvPolynomial.rename π f) = f := by
  have hcomp : (π ∘ π : σ → σ) = id := funext fun x ↦ by change (π * π) x = x; rw [hπ]; rfl
  rw [MvPolynomial.rename_rename, hcomp, MvPolynomial.rename_id_apply]

private lemma swapDividedDiff_congr {σ : Type*} [DecidableEq σ] {a a' b b' : σ}
    (ha : a = a') (hb : b = b') (hab : a ≠ b) (hab' : a' ≠ b') (f : MvPolynomial σ R) :
    PaperLib.MvPolynomial.swapDividedDiff hab f =
      PaperLib.MvPolynomial.swapDividedDiff hab' f := by
  subst ha hb; rfl

private lemma rename_perm_adjDividedDiff (π : Equiv.Perm (Fin n)) (r : Fin (n - 1)) {a b : Fin n}
    (ha : π (strand r) = a) (hb : π (strandSucc r) = b) (hab : a ≠ b)
    (f : MvPolynomial (Fin n) R) :
    MvPolynomial.rename π (PaperLib.MvPolynomial.adjDividedDiff R r f) =
      PaperLib.MvPolynomial.swapDividedDiff hab (MvPolynomial.rename π f) := by
  rw [PaperLib.MvPolynomial.adjDividedDiff_apply,
    PaperLib.MvPolynomial.rename_perm_swapDividedDiff]
  exact swapDividedDiff_congr R ha hb _ _ _

private lemma rename_comp_adjDividedDiff {r s : Fin (n - 1)}
    (ha : transposition r (transposition s (strand r)) = strand s)
    (hb : transposition r (transposition s (strandSucc r)) = strandSucc s)
    (f : MvPolynomial (Fin n) R) :
    MvPolynomial.rename (transposition r)
        (MvPolynomial.rename (transposition s)
          (PaperLib.MvPolynomial.adjDividedDiff R r f)) =
      PaperLib.MvPolynomial.adjDividedDiff R s
        (MvPolynomial.rename (transposition r) (MvPolynomial.rename (transposition s) f)) := by
  rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename,
    show (transposition r ∘ transposition s : Fin n → Fin n) =
      (transposition r * transposition s : Equiv.Perm _) from rfl,
    rename_perm_adjDividedDiff R (transposition r * transposition s) r ha hb
      (strand_ne_strandSucc s), PaperLib.MvPolynomial.adjDividedDiff_apply]

private lemma transposition_strand_of_distant {r t : Fin (n - 1)}
    (hrt : (r : ℕ) + 2 ≤ t ∨ (t : ℕ) + 2 ≤ r) : transposition t (strand r) = strand r := by
  rw [transposition_eq_swap]
  exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)

private lemma transposition_strandSucc_of_distant {r t : Fin (n - 1)}
    (hrt : (r : ℕ) + 2 ≤ t ∨ (t : ℕ) + 2 ≤ r) : transposition t (strandSucc r) = strandSucc r := by
  rw [transposition_eq_swap]
  exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)

@[simp] private lemma inv_transposition (r : Fin (n - 1)) :
    (transposition r)⁻¹ = transposition r := inv_eq_of_mul_eq_one_right (transposition_mul_self r)

@[simp] private lemma transposition_braidLeft_strand0 (r : Fin (n - 2)) :
    transposition (braidLeftIdx r) (braidStrand0 r) = braidStrand1 r := by
  rw [← strand_braidLeftIdx, ← strandSucc_braidLeftIdx]; exact transposition_apply_strand _

@[simp] private lemma transposition_braidLeft_strand1 (r : Fin (n - 2)) :
    transposition (braidLeftIdx r) (braidStrand1 r) = braidStrand0 r := by
  rw [← strand_braidLeftIdx, ← strandSucc_braidLeftIdx]; exact transposition_apply_strandSucc _

@[simp] private lemma transposition_braidLeft_strand2 (r : Fin (n - 2)) :
    transposition (braidLeftIdx r) (braidStrand2 r) = braidStrand2 r := by
  rw [transposition_eq_swap, strand_braidLeftIdx, strandSucc_braidLeftIdx]
  exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])

@[simp] private lemma transposition_braidRight_strand0 (r : Fin (n - 2)) :
    transposition (braidRightIdx r) (braidStrand0 r) = braidStrand0 r := by
  rw [transposition_eq_swap, strand_braidRightIdx, strandSucc_braidRightIdx]
  exact Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])

@[simp] private lemma transposition_braidRight_strand1 (r : Fin (n - 2)) :
    transposition (braidRightIdx r) (braidStrand1 r) = braidStrand2 r := by
  rw [← strand_braidRightIdx, ← strandSucc_braidRightIdx]; exact transposition_apply_strand _

@[simp] private lemma transposition_braidRight_strand2 (r : Fin (n - 2)) :
    transposition (braidRightIdx r) (braidStrand2 r) = braidStrand1 r := by
  rw [← strand_braidRightIdx, ← strandSucc_braidRightIdx]; exact transposition_apply_strandSucc _

private noncomputable def pairFactor (u v : MvPolynomial (Fin n) R) (x y : I) :
    MvPolynomial (Fin n) R := if x < y then 1 else evalPair u v (Q y x)

private lemma rename_pairFactor (π : Equiv.Perm (Fin n)) (u v : MvPolynomial (Fin n) R) (x y : I) :
    MvPolynomial.rename π (pairFactor R Q u v x y) =
      pairFactor R Q (MvPolynomial.rename π u) (MvPolynomial.rename π v) x y := by
  dsimp only [pairFactor]; split_ifs
  · exact map_one _
  · exact PaperLib.QuiverHecke.map_evalPair (MvPolynomial.rename (R := R) π) u v (Q y x)

private lemma adjDividedDiff_mul_mul_of_swap (s : Fin (n - 1)) {p q : MvPolynomial (Fin n) R}
    (hp : MvPolynomial.rename (transposition s) p = q)
    (hq : MvPolynomial.rename (transposition s) q = p) (g : MvPolynomial (Fin n) R) :
    PaperLib.MvPolynomial.adjDividedDiff R s (p * (q * g)) =
      p * (q * PaperLib.MvPolynomial.adjDividedDiff R s g) := by
  have hinv : MvPolynomial.rename (Equiv.swap (strand s) (strandSucc s)) (p * q) = p * q := by
    rw [← transposition_eq_swap, map_mul, hp, hq, mul_comm]
  rw [← mul_assoc, PaperLib.MvPolynomial.adjDividedDiff_apply,
    PaperLib.MvPolynomial.swapDividedDiff_mul_of_rename_swap_eq (strand_ne_strandSucc s) hinv,
    ← PaperLib.MvPolynomial.adjDividedDiff_apply, mul_assoc]

private lemma polyEndPsi_single_of_ne (r : Fin (n - 1)) {i : Fin n → I}
    (h : i (strand r) ≠ i (strandSucc r)) (f : MvPolynomial (Fin n) R) :
    polyEndPsi R Q r (Pi.single i f) =
      Pi.single (permAct (transposition r) i)
        (pairFactor R Q (MvPolynomial.X (strand r)) (MvPolynomial.X (strandSucc r))
          (i (strand r)) (i (strandSucc r)) * MvPolynomial.rename (transposition r) f) := by
  rw [polyEndPsi_single]; simp only [h, ↓reduceIte, pairFactor]; split_ifs <;> simp

/-- Crossing weight-shift relation `Ψ_r * E(i) = E(s_r · i) * Ψ_r`. -/
theorem polyEndPsi_mul_polyEndE (r : Fin (n - 1)) (i : Fin n → I) :
    polyEndPsi R Q r * polyEndE R i =
      polyEndE R (permAct (transposition r) i) * polyEndPsi R Q r := by
  apply LinearMap.ext; intro v; funext j
  rw [mul_apply_eq_comp, mul_apply_eq_comp, polyEndE_apply_eq_single, polyEndE_apply]
  by_cases heq : i (strand r) = i (strandSucc r)
  · have hfix : permAct (transposition r) i = i :=
      transposition_eq_swap r ▸ permAct_swap_eq_self heq
    rw [hfix, polyEndPsi_single_of_eq R Q r heq]
    by_cases hj : j = i
    · subst hj; simp [heq]
    · simp [hj]
  · rw [polyEndPsi_single_of_ne R Q r heq]
    by_cases hj : j = permAct (transposition r) i
    · subst hj
      simp only [↓reduceIte, Pi.single_eq_same, polyEndPsi_apply, permAct_transposition_apply,
        transposition_apply_strand, transposition_apply_strandSucc, Ne.symm heq,
        permAct_transposition_self, pairFactor]; split_ifs <;> simp
    · simp [hj]

/-- Dot-crossing relation `(Ψ_r Y_k - Y_{s_r(k)} Ψ_r) E(i)` in the polynomial representation. -/
theorem polyEndPsi_polyEndY_sub_mul_polyEndE (r : Fin (n - 1)) (k : Fin n) (i : Fin n → I) :
    (polyEndPsi R Q r * polyEndY R k -
        polyEndY R (transposition r k) * polyEndPsi R Q r) * polyEndE R i =
      if i (strand r) = i (strandSucc r) then
        (if k = strand r then -polyEndE R i
          else if k = strandSucc r then polyEndE R i else 0)
      else 0 := by
  apply LinearMap.ext; intro v
  rw [mul_apply_eq_comp, polyEndE_apply_eq_single]
  change polyEndPsi R Q r (polyEndY R k (Pi.single i (v i))) -
      polyEndY R (transposition r k) (polyEndPsi R Q r (Pi.single i (v i))) = _
  rw [polyEndY_single]
  by_cases heq : i (strand r) = i (strandSucc r)
  · simp only [heq, ↓reduceIte, polyEndPsi_single_of_eq R Q r heq, polyEndY_single,
      ← Pi.single_sub]
    have hleib : PaperLib.MvPolynomial.adjDividedDiff R r (MvPolynomial.X k * v i) -
        MvPolynomial.X (transposition r k) * PaperLib.MvPolynomial.adjDividedDiff R r (v i) =
        PaperLib.MvPolynomial.swapDividedDiff
          (strand_ne_strandSucc r) (MvPolynomial.X k) * v i := by
      rw [PaperLib.MvPolynomial.adjDividedDiff_apply,
        PaperLib.MvPolynomial.adjDividedDiff_apply,
        PaperLib.MvPolynomial.swapDividedDiff_mul, ← transposition_eq_swap, MvPolynomial.rename_X,
        add_sub_cancel_right]
    rw [show -PaperLib.MvPolynomial.adjDividedDiff R r (MvPolynomial.X k * v i) -
        MvPolynomial.X (transposition r k) * -PaperLib.MvPolynomial.adjDividedDiff R r (v i) =
        -(PaperLib.MvPolynomial.swapDividedDiff
          (strand_ne_strandSucc r) (MvPolynomial.X k) * v i) by
      linear_combination -hleib]
    by_cases hk0 : k = strand r
    · subst hk0
      simp [PaperLib.MvPolynomial.swapDividedDiff_X_left, Pi.single_neg, polyEndE_apply_eq_single]
    · by_cases hk1 : k = strandSucc r
      · subst hk1
        simp [hk0, PaperLib.MvPolynomial.swapDividedDiff_X_right, polyEndE_apply_eq_single]
      · simp [hk0, hk1,
          PaperLib.MvPolynomial.swapDividedDiff_X_of_ne (strand_ne_strandSucc r) hk0 hk1]
  · simp only [heq, ↓reduceIte, LinearMap.zero_apply, polyEndPsi_single_of_ne R Q r heq,
      polyEndY_single, map_mul, MvPolynomial.rename_X, ← Pi.single_sub]
    exact (congrArg (Pi.single _) (by ring)).trans (Pi.single_zero _)

/-- Quadratic crossing relation `Ψ_r^2 E(i) = evalPair (Y_r) (Y_{r+1}) (Q_{i_r, i_{r+1}}) E(i)`. -/
theorem polyEndPsi_sq_mul_polyEndE [NilHecke.IsParameterMatrix (varSwap R).toRingHom Q]
    (r : Fin (n - 1)) (i : Fin n → I) :
    polyEndPsi R Q r * polyEndPsi R Q r * polyEndE R i =
      evalPair (polyEndY R (strand r)) (polyEndY R (strandSucc r))
        (Q (i (strand r)) (i (strandSucc r))) * polyEndE R i := by
  apply LinearMap.ext; intro v
  rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, polyEndE_apply_eq_single,
    polyEndY_def, polyEndY_def, ← PaperLib.QuiverHecke.map_evalPair (polyEndMul R I n),
    polyEndMul_single]
  rcases lt_trichotomy (i (strand r)) (i (strandSucc r)) with hlt | heq | hgt
  · rw [polyEndPsi_single_of_lt R Q r hlt,
      polyEndPsi_single_of_gt R Q r (by simpa [permAct_transposition_apply] using hlt),
      permAct_transposition_self, permAct_transposition_apply, permAct_transposition_apply,
      transposition_apply_strand, transposition_apply_strandSucc,
      rename_perm_self R (transposition_mul_self r)]
  · rw [polyEndPsi_single_of_eq R Q r heq, polyEndPsi_single_of_eq R Q r heq,
      map_neg, neg_neg, PaperLib.MvPolynomial.adjDividedDiff_apply,
      PaperLib.MvPolynomial.adjDividedDiff_apply,
      PaperLib.MvPolynomial.swapDividedDiff_swapDividedDiff_self, heq,
      NilHecke.IsParameterMatrix.apply_self (varSwap R).toRingHom Q, map_zero, zero_mul]
  · rw [polyEndPsi_single_of_gt R Q r hgt,
      polyEndPsi_single_of_lt R Q r (by simpa [permAct_transposition_apply] using hgt),
      permAct_transposition_self, map_mul,
      PaperLib.QuiverHecke.map_evalPair (MvPolynomial.rename (R := R) (transposition r)),
      MvPolynomial.rename_X, MvPolynomial.rename_X, transposition_apply_strand,
      transposition_apply_strandSucc, evalPair_parameterMatrix_swap Q (Commute.all _ _),
      rename_perm_self R (transposition_mul_self r)]

private lemma polyEnd_psi_comm_eq_ne {r t : Fin (n - 1)}
    (hrt : (r : ℕ) + 2 ≤ t ∨ (t : ℕ) + 2 ≤ r) {i : Fin n → I}
    (hr : i (strand r) = i (strandSucc r)) (ht : i (strand t) ≠ i (strandSucc t))
    (f : MvPolynomial (Fin n) R) :
    polyEndPsi R Q r (polyEndPsi R Q t (Pi.single i f)) =
      polyEndPsi R Q t (polyEndPsi R Q r (Pi.single i f)) := by
  have hr' : permAct (transposition t) i (strand r) = permAct (transposition t) i (strandSucc r) :=
    by simp [transposition_strand_of_distant hrt, transposition_strandSucc_of_distant hrt, hr]
  have hinv : MvPolynomial.rename (Equiv.swap (strand r) (strandSucc r))
      (pairFactor R Q (MvPolynomial.X (strand t)) (MvPolynomial.X (strandSucc t))
        (i (strand t)) (i (strandSucc t))) =
      pairFactor R Q (MvPolynomial.X (strand t)) (MvPolynomial.X (strandSucc t))
        (i (strand t)) (i (strandSucc t)) := by
    rw [← transposition_eq_swap, rename_pairFactor, MvPolynomial.rename_X, MvPolynomial.rename_X,
      transposition_strand_of_distant hrt.symm, transposition_strandSucc_of_distant hrt.symm]
  rw [polyEndPsi_single_of_ne R Q t ht, polyEndPsi_single_of_eq R Q r hr',
    polyEndPsi_single_of_eq R Q r hr, polyEndPsi_single_of_ne R Q t ht, map_neg, mul_neg,
    PaperLib.MvPolynomial.adjDividedDiff_apply,
    PaperLib.MvPolynomial.swapDividedDiff_mul_of_rename_swap_eq (strand_ne_strandSucc r) hinv,
    ← PaperLib.MvPolynomial.adjDividedDiff_apply,
    rename_perm_adjDividedDiff R (transposition t) r (transposition_strand_of_distant hrt)
      (transposition_strandSucc_of_distant hrt) (strand_ne_strandSucc r),
    ← PaperLib.MvPolynomial.adjDividedDiff_apply]

private lemma polyEnd_psi_comm_single {r t : Fin (n - 1)}
    (hrt : (r : ℕ) + 2 ≤ t ∨ (t : ℕ) + 2 ≤ r) (i : Fin n → I) (f : MvPolynomial (Fin n) R) :
    polyEndPsi R Q r (polyEndPsi R Q t (Pi.single i f)) =
      polyEndPsi R Q t (polyEndPsi R Q r (Pi.single i f)) := by
  by_cases hr : i (strand r) = i (strandSucc r)
  · by_cases ht : i (strand t) = i (strandSucc t)
    · rw [polyEndPsi_single_of_eq R Q t ht, polyEndPsi_single_of_eq R Q r hr,
        polyEndPsi_single_of_eq R Q r hr, polyEndPsi_single_of_eq R Q t ht,
        map_neg, neg_neg, map_neg, neg_neg]
      exact congrArg (Pi.single i)
        (LinearMap.congr_fun (PaperLib.MvPolynomial.adjDividedDiff_comm (R := R) hrt) f)
    · exact polyEnd_psi_comm_eq_ne R Q hrt hr ht f
  · by_cases ht : i (strand t) = i (strandSucc t)
    · exact (polyEnd_psi_comm_eq_ne R Q hrt.symm ht hr f).symm
    · have hperm : permAct (transposition r) (permAct (transposition t) i) =
          permAct (transposition t) (permAct (transposition r) i) := by
        simpa only [permAct_mul] using
          congrArg (fun σ ↦ permAct σ i) (transposition_mul_transposition_comm hrt)
      have hren : MvPolynomial.rename (transposition r) (MvPolynomial.rename (transposition t) f) =
          MvPolynomial.rename (transposition t) (MvPolynomial.rename (transposition r) f) := by
        rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename]
        exact congrArg (fun g : Fin n → Fin n ↦ MvPolynomial.rename g f) (funext fun x ↦
          congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ x) (transposition_mul_transposition_comm hrt))
      rw [polyEndPsi_single_of_ne R Q t ht,
        polyEndPsi_single_of_ne R Q r (by simpa [transposition_strand_of_distant hrt,
          transposition_strandSucc_of_distant hrt] using hr),
        polyEndPsi_single_of_ne R Q r hr,
        polyEndPsi_single_of_ne R Q t (by simpa [transposition_strand_of_distant hrt.symm,
          transposition_strandSucc_of_distant hrt.symm] using ht), hperm]
      simp only [permAct_apply, inv_transposition, transposition_strand_of_distant hrt,
        transposition_strandSucc_of_distant hrt, transposition_strand_of_distant hrt.symm,
        transposition_strandSucc_of_distant hrt.symm, map_mul, rename_pairFactor,
        MvPolynomial.rename_X, hren]
      exact congrArg (Pi.single _) (by ring)

/-- Distant crossing commutation `Ψ_r * Ψ_t = Ψ_t * Ψ_r` when `r + 2 ≤ t` or `t + 2 ≤ r`. -/
theorem polyEndPsi_mul_polyEndPsi_of_distant {r t : Fin (n - 1)}
    (hrt : (r : ℕ) + 2 ≤ t ∨ (t : ℕ) + 2 ≤ r) :
    polyEndPsi R Q r * polyEndPsi R Q t = polyEndPsi R Q t * polyEndPsi R Q r := by
  apply LinearMap.ext; intro v; funext j
  let S : Finset (Fin n → I) := {j, permAct (transposition r) j, permAct (transposition t) j,
    permAct (transposition t) (permAct (transposition r) j)}
  let w : (Fin n → I) → MvPolynomial (Fin n) R := ∑ i ∈ S, Pi.single i (v i)
  have hw (k : Fin n → I) (hk : k ∈ S) : w k = v k := by simp [w, Pi.single_apply, hk]
  have hrt_j : permAct (transposition r) (permAct (transposition t) j) =
      permAct (transposition t) (permAct (transposition r) j) := by
    rw [← permAct_mul, ← permAct_mul, transposition_mul_transposition_comm hrt]
  change polyEndPsi R Q r (polyEndPsi R Q t v) j = polyEndPsi R Q t (polyEndPsi R Q r v) j
  rw [← polyEndPsi_apply_congr R Q r
      (polyEndPsi_apply_congr R Q t (hw j (by simp [S])) (hw _ (by simp [S])))
      (polyEndPsi_apply_congr R Q t (hw _ (by simp [S])) (hw _ (by simp [S]))),
    ← polyEndPsi_apply_congr R Q t
      (polyEndPsi_apply_congr R Q r (hw j (by simp [S])) (hw _ (by simp [S])))
      (polyEndPsi_apply_congr R Q r (hw _ (by simp [S])) (hw _ (by rw [hrt_j]; simp [S])))]
  exact congrFun (by simp only [w, map_sum]; exact Finset.sum_congr rfl fun i _ ↦
    polyEnd_psi_comm_single R Q hrt i (v i)) j

private lemma polyEnd_psi_braid_eq_ends [NilHecke.IsParameterMatrix (varSwap R).toRingHom Q]
    (r : Fin (n - 2)) {i : Fin n → I}
    (h02 : i (braidStrand0 r) = i (braidStrand2 r))
    (h01 : i (braidStrand0 r) ≠ i (braidStrand1 r)) (f : MvPolynomial (Fin n) R) :
    polyEndPsi R Q (braidRightIdx r)
        (polyEndPsi R Q (braidLeftIdx r) (polyEndPsi R Q (braidRightIdx r) (Pi.single i f))) -
      polyEndPsi R Q (braidLeftIdx r)
        (polyEndPsi R Q (braidRightIdx r) (polyEndPsi R Q (braidLeftIdx r) (Pi.single i f))) =
      Pi.single i
        (evalTriple (MvPolynomial.X (braidStrand0 r)) (MvPolynomial.X (braidStrand1 r))
          (MvPolynomial.X (braidStrand2 r))
          (braidDiffMatrix Q (i (braidStrand0 r)) (i (braidStrand1 r))) * f) := by
  have hk02 : braidStrand0 r ≠ braidStrand2 r := by simp [Fin.ext_iff]
  have hconj1 := rename_perm_adjDividedDiff R (transposition (braidRightIdx r))
    (braidLeftIdx r) (by simp) (by simp) hk02
  have hconj0 := rename_perm_adjDividedDiff R (transposition (braidLeftIdx r))
    (braidRightIdx r) (by simp) (by simp) hk02
  have hswapP : MvPolynomial.rename (Equiv.swap (braidStrand0 r) (braidStrand2 r))
      (evalPair (MvPolynomial.X (braidStrand0 r) : MvPolynomial (Fin n) R)
        (MvPolynomial.X (braidStrand1 r)) (Q (i (braidStrand0 r)) (i (braidStrand1 r)))) =
      evalPair (MvPolynomial.X (braidStrand2 r) : MvPolynomial (Fin n) R)
        (MvPolynomial.X (braidStrand1 r)) (Q (i (braidStrand0 r)) (i (braidStrand1 r))) := by
    rw [PaperLib.QuiverHecke.map_evalPair
        (MvPolynomial.rename (R := R) (Equiv.swap (braidStrand0 r) (braidStrand2 r))),
      MvPolynomial.rename_X, MvPolynomial.rename_X, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
  have hdP : PaperLib.MvPolynomial.swapDividedDiff (R := R) hk02
      (evalPair (MvPolynomial.X (braidStrand0 r) : MvPolynomial (Fin n) R)
        (MvPolynomial.X (braidStrand1 r)) (Q (i (braidStrand0 r)) (i (braidStrand1 r)))) =
      evalTriple (MvPolynomial.X (braidStrand0 r) : MvPolynomial (Fin n) R)
        (MvPolynomial.X (braidStrand1 r)) (MvPolynomial.X (braidStrand2 r))
        (braidDiffMatrix Q (i (braidStrand0 r)) (i (braidStrand1 r))) := by
    rw [PaperLib.MvPolynomial.swapDividedDiff_eq_iff, hswapP, braidDiffMatrix_apply,
      sub_mul_evalTriple_klrBraidDiff (Commute.all _ _) (Commute.all _ _) (Commute.all _ _)]
  have hparam : ∀ u v : MvPolynomial (Fin n) R,
      evalPair u v (Q (i (braidStrand1 r)) (i (braidStrand0 r))) =
        evalPair v u (Q (i (braidStrand0 r)) (i (braidStrand1 r))) := fun u v ↦
    evalPair_parameterMatrix_swap Q (Commute.all u v) (i (braidStrand0 r)) (i (braidStrand1 r))
  rcases lt_or_gt_of_ne h01 with hab | hba
  · rw [polyEndPsi_single_of_gt R Q (braidRightIdx r) (by simpa [← h02] using hab),
      polyEndPsi_single_of_eq R Q (braidLeftIdx r) (by simp [h02]),
      polyEndPsi_single_of_lt R Q (braidRightIdx r) (by simpa [← h02] using hab),
      permAct_transposition_self,
      polyEndPsi_single_of_lt R Q (braidLeftIdx r) (by simpa using hab),
      polyEndPsi_single_of_eq R Q (braidRightIdx r) (by simp [h02]),
      polyEndPsi_single_of_gt R Q (braidLeftIdx r) (by simpa using hab),
      permAct_transposition_self]
    simp only [strand_braidLeftIdx, strandSucc_braidLeftIdx, strand_braidRightIdx,
      strandSucc_braidRightIdx, permAct_apply, inv_transposition, transposition_braidLeft_strand0,
      transposition_braidLeft_strand1, ← h02, map_neg, mul_neg, hconj1, hconj0, map_mul,
      PaperLib.QuiverHecke.map_evalPair (MvPolynomial.rename (R := R) (transposition _)),
      MvPolynomial.rename_X, transposition_braidRight_strand1, transposition_braidRight_strand2,
      rename_perm_self R (transposition_mul_self _), ← hswapP,
      PaperLib.MvPolynomial.swapDividedDiff_mul hk02,
      PaperLib.MvPolynomial.swapDividedDiff_rename_swap_self hk02,
      rename_perm_self R (Equiv.swap_mul_self _ _), hdP, ← Pi.single_sub]
    exact congrArg (Pi.single i) (by ring)
  · rw [polyEndPsi_single_of_lt R Q (braidRightIdx r) (by simpa [← h02] using hba),
      polyEndPsi_single_of_eq R Q (braidLeftIdx r) (by simp [h02]),
      polyEndPsi_single_of_gt R Q (braidRightIdx r) (by simpa [← h02] using hba),
      permAct_transposition_self,
      polyEndPsi_single_of_gt R Q (braidLeftIdx r) (by simpa using hba),
      polyEndPsi_single_of_eq R Q (braidRightIdx r) (by simp [h02]),
      polyEndPsi_single_of_lt R Q (braidLeftIdx r) (by simpa using hba),
      permAct_transposition_self]
    simp only [strand_braidLeftIdx, strandSucc_braidLeftIdx, strand_braidRightIdx,
      strandSucc_braidRightIdx, permAct_apply, inv_transposition, transposition_braidRight_strand1,
      transposition_braidRight_strand2, ← h02, map_neg, mul_neg, hconj1, hconj0, map_mul,
      PaperLib.QuiverHecke.map_evalPair (MvPolynomial.rename (R := R) (transposition _)),
      MvPolynomial.rename_X, transposition_braidLeft_strand0, transposition_braidLeft_strand1,
      rename_perm_self R (transposition_mul_self _), hparam,
      PaperLib.MvPolynomial.swapDividedDiff_mul hk02, hswapP, hdP, ← Pi.single_sub]
    exact congrArg (Pi.single i) (by ring)

private lemma polyEnd_psi_braid_ne_ends (r : Fin (n - 2)) {i : Fin n → I}
    (h02 : i (braidStrand0 r) ≠ i (braidStrand2 r)) (f : MvPolynomial (Fin n) R) :
    polyEndPsi R Q (braidRightIdx r)
        (polyEndPsi R Q (braidLeftIdx r) (polyEndPsi R Q (braidRightIdx r) (Pi.single i f))) =
      polyEndPsi R Q (braidLeftIdx r)
        (polyEndPsi R Q (braidRightIdx r) (polyEndPsi R Q (braidLeftIdx r) (Pi.single i f))) := by
  by_cases h01 : i (braidStrand0 r) = i (braidStrand1 r)
  · have h12 : i (braidStrand1 r) ≠ i (braidStrand2 r) := fun h ↦ h02 (h01.trans h)
    rw [polyEndPsi_single_of_ne R Q (braidRightIdx r) (by simpa using h12),
      polyEndPsi_single_of_ne R Q (braidLeftIdx r) (by simpa using h02),
      polyEndPsi_single_of_eq R Q (braidRightIdx r) (by simp [h01]),
      polyEndPsi_single_of_eq R Q (braidLeftIdx r) (by simpa using h01),
      polyEndPsi_single_of_ne R Q (braidRightIdx r) (by simpa using h12),
      polyEndPsi_single_of_ne R Q (braidLeftIdx r) (by simpa using h02)]
    simp only [strand_braidLeftIdx, strandSucc_braidLeftIdx, strand_braidRightIdx,
      strandSucc_braidRightIdx, permAct_apply, inv_transposition, transposition_braidRight_strand0,
      transposition_braidRight_strand1, ← h01, map_mul, map_neg, mul_neg, rename_pairFactor,
      MvPolynomial.rename_X, transposition_braidLeft_strand1, transposition_braidLeft_strand2,
      rename_comp_adjDividedDiff R (r := braidLeftIdx r) (s := braidRightIdx r) (by simp) (by simp)]
    exact congrArg (Pi.single _) (congrArg Neg.neg <| adjDividedDiff_mul_mul_of_swap R
      (braidRightIdx r) (by simp [rename_pairFactor]) (by simp [rename_pairFactor]) _)
  · by_cases h12 : i (braidStrand1 r) = i (braidStrand2 r)
    · rw [polyEndPsi_single_of_eq R Q (braidRightIdx r) (by simpa using h12),
        polyEndPsi_single_of_ne R Q (braidLeftIdx r) (by simpa using h01),
        polyEndPsi_single_of_ne R Q (braidRightIdx r) (by simpa using h02),
        polyEndPsi_single_of_ne R Q (braidLeftIdx r) (by simpa using h01),
        polyEndPsi_single_of_ne R Q (braidRightIdx r) (by simpa using h02),
        polyEndPsi_single_of_eq R Q (braidLeftIdx r) (by simp [h12])]
      simp only [strand_braidLeftIdx, strandSucc_braidLeftIdx, strand_braidRightIdx,
        strandSucc_braidRightIdx, permAct_apply, inv_transposition,
        transposition_braidLeft_strand1, transposition_braidLeft_strand2, ← h12, map_mul, map_neg,
        mul_neg, rename_pairFactor, MvPolynomial.rename_X, transposition_braidRight_strand0,
        transposition_braidRight_strand1,
        rename_comp_adjDividedDiff R (r := braidRightIdx r) (s := braidLeftIdx r) (by simp)
          (by simp)]
      exact congrArg (Pi.single _) (congrArg Neg.neg <| (adjDividedDiff_mul_mul_of_swap R
        (braidLeftIdx r) (by simp [rename_pairFactor]) (by simp [rename_pairFactor]) _).symm)
    · have hbr := (transposition_braidRight_braidLeft_braidRight r).trans
        (transposition_braidLeft_braidRight_braidLeft r).symm
      have hperm : permAct (transposition (braidRightIdx r))
          (permAct (transposition (braidLeftIdx r)) (permAct (transposition (braidRightIdx r)) i)) =
          permAct (transposition (braidLeftIdx r))
            (permAct (transposition (braidRightIdx r))
              (permAct (transposition (braidLeftIdx r)) i)) := by
        simpa only [permAct_mul] using congrArg (fun σ ↦ permAct σ i) hbr
      have hren : MvPolynomial.rename (transposition (braidRightIdx r))
          (MvPolynomial.rename (transposition (braidLeftIdx r))
            (MvPolynomial.rename (transposition (braidRightIdx r)) f)) =
          MvPolynomial.rename (transposition (braidLeftIdx r))
            (MvPolynomial.rename (transposition (braidRightIdx r))
              (MvPolynomial.rename (transposition (braidLeftIdx r)) f)) := by
        rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename, MvPolynomial.rename_rename,
          MvPolynomial.rename_rename]
        exact congrArg (fun g : Fin n → Fin n ↦ MvPolynomial.rename g f)
          (funext fun x ↦ congrArg (fun σ : Equiv.Perm (Fin n) ↦ σ x) hbr)
      rw [polyEndPsi_single_of_ne R Q (braidRightIdx r) (by simpa using h12),
        polyEndPsi_single_of_ne R Q (braidLeftIdx r) (by simpa using h02),
        polyEndPsi_single_of_ne R Q (braidRightIdx r) (by simpa using h01),
        polyEndPsi_single_of_ne R Q (braidLeftIdx r) (by simpa using h01),
        polyEndPsi_single_of_ne R Q (braidRightIdx r) (by simpa using h02),
        polyEndPsi_single_of_ne R Q (braidLeftIdx r) (by simpa using h12), hperm]
      simp only [strand_braidLeftIdx, strandSucc_braidLeftIdx, strand_braidRightIdx,
        strandSucc_braidRightIdx, permAct_apply, inv_transposition,
        transposition_braidLeft_strand0, transposition_braidLeft_strand1,
        transposition_braidLeft_strand2, transposition_braidRight_strand0,
        transposition_braidRight_strand1, transposition_braidRight_strand2, map_mul,
        rename_pairFactor, MvPolynomial.rename_X, hren]
      exact congrArg (Pi.single _) (by ring)

/-- Deformed KLR braid relation `(Ψ_{r+1} Ψ_r Ψ_{r+1} - Ψ_r Ψ_{r+1} Ψ_r) E(i)` in the polynomial
representation. -/
theorem polyEndPsi_braid_mul_polyEndE [NilHecke.IsParameterMatrix (varSwap R).toRingHom Q]
    (r : Fin (n - 2)) (i : Fin n → I) :
    (polyEndPsi R Q (braidRightIdx r) * polyEndPsi R Q (braidLeftIdx r) *
          polyEndPsi R Q (braidRightIdx r) -
        polyEndPsi R Q (braidLeftIdx r) * polyEndPsi R Q (braidRightIdx r) *
          polyEndPsi R Q (braidLeftIdx r)) * polyEndE R i =
      if i (braidStrand0 r) = i (braidStrand2 r) then
        evalTriple (polyEndY R (braidStrand0 r)) (polyEndY R (braidStrand1 r))
          (polyEndY R (braidStrand2 r))
          (braidDiffMatrix Q (i (braidStrand0 r)) (i (braidStrand1 r))) * polyEndE R i
      else 0 := by
  apply LinearMap.ext; intro v
  rw [mul_apply_eq_comp, polyEndE_apply_eq_single]
  change polyEndPsi R Q (braidRightIdx r)
      (polyEndPsi R Q (braidLeftIdx r) (polyEndPsi R Q (braidRightIdx r) (Pi.single i (v i)))) -
    polyEndPsi R Q (braidLeftIdx r)
      (polyEndPsi R Q (braidRightIdx r) (polyEndPsi R Q (braidLeftIdx r) (Pi.single i (v i)))) = _
  by_cases h02 : i (braidStrand0 r) = i (braidStrand2 r)
  · simp only [h02, ↓reduceIte, mul_apply_eq_comp, polyEndE_apply_eq_single, polyEndY_def,
      ← PaperLib.QuiverHecke.map_evalTriple (polyEndMul R I n), polyEndMul_single]
    rw [← h02]
    by_cases h01 : i (braidStrand0 r) = i (braidStrand1 r)
    · have hr0 : i (strand (braidLeftIdx r)) = i (strandSucc (braidLeftIdx r)) := by
        simpa using h01
      have hr1 : i (strand (braidRightIdx r)) = i (strandSucc (braidRightIdx r)) := by
        simpa using h01.symm.trans h02
      simp only [polyEndPsi_single_of_eq R Q _ hr0, polyEndPsi_single_of_eq R Q _ hr1,
        ← h01, braidDiffMatrix_diag Q, map_zero, zero_mul, Pi.single_zero, map_neg, neg_neg]
      have hb := LinearMap.congr_fun
        (PaperLib.MvPolynomial.adjDividedDiff_braid (R := R) (r := braidLeftIdx r)
          (s := braidRightIdx r) (Or.inl (by simp))).symm (v i)
      simp only [mul_apply_eq_comp] at hb; rw [hb, sub_self]
    · exact polyEnd_psi_braid_eq_ends R Q r h02 h01 (v i)
  · simp only [h02, ↓reduceIte, LinearMap.zero_apply]
    exact sub_eq_zero.mpr (polyEnd_psi_braid_ne_ends R Q r h02 (v i))

end PolyEndPsiAndRelations

section PolyRep

variable (R : Type*) [CommRing R] {I : Type*} [Fintype I] [LinearOrder I]
  (Q : Matrix I I (MvPolynomial (Fin 2) R))
  [NilHecke.IsParameterMatrix (PaperLib.QuiverHecke.varSwap R).toRingHom Q]

/-- Rouquier's polynomial representation
`polyRep R Q n : QuiverHeckeAlgebra R Q n →ₐ[R] Module.End R ((Fin n → I) → MvPolynomial (Fin n) R)`
sending `e j ↦ polyEndE R j`, `y k ↦ polyEndY R k`, and `psi r ↦ polyEndPsi R Q r`. -/
noncomputable def polyRep (n : ℕ) :
    QuiverHeckeAlgebra R Q n →ₐ[R] Module.End R ((Fin n → I) → MvPolynomial (Fin n) R) :=
  lift (polyEndE R) (polyEndY R) (polyEndPsi R Q)
    (polyEndE_sum R n) (polyEndE_mul_polyEndE R) (polyEndY_mul_polyEndE R)
    (polyEndY_mul_polyEndY R) (polyEndPsi_mul_polyEndE R Q)
    (polyEndPsi_polyEndY_sub_mul_polyEndE R Q) (polyEndPsi_sq_mul_polyEndE R Q)
    (fun _ _ hrt ↦ polyEndPsi_mul_polyEndPsi_of_distant R Q hrt)
    (polyEndPsi_braid_mul_polyEndE R Q)

/-- Definitional unfolding of `polyRep R Q n`. -/
lemma polyRep_def (n : ℕ) :
    polyRep R Q n = lift (polyEndE R) (polyEndY R) (polyEndPsi R Q)
      (polyEndE_sum R n) (polyEndE_mul_polyEndE R) (polyEndY_mul_polyEndE R)
      (polyEndY_mul_polyEndY R) (polyEndPsi_mul_polyEndE R Q)
      (polyEndPsi_polyEndY_sub_mul_polyEndE R Q) (polyEndPsi_sq_mul_polyEndE R Q)
      (fun _ _ hrt ↦ polyEndPsi_mul_polyEndPsi_of_distant R Q hrt)
      (polyEndPsi_braid_mul_polyEndE R Q) := (rfl)

/-- `polyRep` sends every weight idempotent `e R Q j` to `polyEndE R j`. -/
@[simp, grind =] theorem polyRep_e {n : ℕ} (j : Fin n → I) :
    polyRep R Q n (e R Q j) = polyEndE R j := lift_e _ _ _ _ _ _ _ _ _ _ _ _ j

/-- `polyRep` sends every polynomial dot generator `y R Q k` to `polyEndY R k`. -/
@[simp, grind =] theorem polyRep_y {n : ℕ} (k : Fin n) :
    polyRep R Q n (y R Q k) = polyEndY R k := lift_y _ _ _ _ _ _ _ _ _ _ _ _ k

/-- `polyRep` sends every crossing generator `psi R Q r` to `polyEndPsi R Q r`. -/
@[simp, grind =] theorem polyRep_psi {n : ℕ} (r : Fin (n - 1)) :
    polyRep R Q n (psi R Q r) = polyEndPsi R Q r := lift_psi _ _ _ _ _ _ _ _ _ _ _ _ r

variable {R Q} in
/-- Uniqueness of Rouquier's polynomial representation on `QuiverHeckeAlgebra R Q n`. -/
theorem polyRep_unique {n : ℕ}
    (Φ : QuiverHeckeAlgebra R Q n →ₐ[R] Module.End R ((Fin n → I) → MvPolynomial (Fin n) R))
    (he : ∀ j : Fin n → I, Φ (e R Q j) = polyEndE R j)
    (hy : ∀ k : Fin n, Φ (y R Q k) = polyEndY R k)
    (hpsi : ∀ r : Fin (n - 1), Φ (psi R Q r) = polyEndPsi R Q r) : Φ = polyRep R Q n :=
  hom_ext (fun j ↦ (he j).trans (polyRep_e R Q j).symm)
    (fun k ↦ (hy k).trans (polyRep_y R Q k).symm)
    (fun r ↦ (hpsi r).trans (polyRep_psi R Q r).symm)

/-- Existence and uniqueness of the `R`-algebra homomorphism `QuiverHeckeAlgebra R Q n →ₐ[R]
Module.End R ((Fin n → I) → MvPolynomial (Fin n) R)` sending `e j ↦ polyEndE R j`,
`y k ↦ polyEndY R k`, and `psi r ↦ polyEndPsi R Q r`. -/
theorem existsUnique_polyRep (n : ℕ) :
    ∃! Φ : QuiverHeckeAlgebra R Q n →ₐ[R] Module.End R ((Fin n → I) → MvPolynomial (Fin n) R),
      (∀ j : Fin n → I, Φ (e R Q j) = polyEndE R j) ∧
      (∀ k : Fin n, Φ (y R Q k) = polyEndY R k) ∧
      (∀ r : Fin (n - 1), Φ (psi R Q r) = polyEndPsi R Q r) :=
  ⟨polyRep R Q n, ⟨polyRep_e R Q, polyRep_y R Q, polyRep_psi R Q⟩,
    fun Φ ⟨he, hy, hpsi⟩ ↦ polyRep_unique Φ he hy hpsi⟩

end PolyRep

section DotDefs

variable (R : Type*) [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
  (Q : Matrix I I (MvPolynomial (Fin 2) R))

/-- Commutative dot subalgebra of `QuiverHeckeAlgebra R Q n` generated by `Set.range (y R Q)`. -/
def dotSubalgebra (n : ℕ) : Subalgebra R (QuiverHeckeAlgebra R Q n) :=
  Algebra.adjoin R (Set.range (y R Q : Fin n → QuiverHeckeAlgebra R Q n))

/-- Definitional unfolding of `dotSubalgebra R Q n`. -/
lemma dotSubalgebra_def (n : ℕ) :
    dotSubalgebra R Q n =
      Algebra.adjoin R (Set.range (y R Q : Fin n → QuiverHeckeAlgebra R Q n)) := (rfl)

/-- Every dot generator `y R Q k` lies in `dotSubalgebra R Q n`. -/
theorem y_mem_dotSubalgebra {n : ℕ} (k : Fin n) : y R Q k ∈ dotSubalgebra R Q n :=
  Algebra.subset_adjoin ⟨k, rfl⟩

/-- `dotSubalgebra R Q n` is multiplicatively commutative by `y_mul_y`. -/
instance instIsMulCommutativeDotSubalgebra (n : ℕ) :
    IsMulCommutative (dotSubalgebra R Q n) := by
  refine Algebra.isMulCommutative_adjoin R ?_; rintro _ ⟨k, rfl⟩ _ ⟨l, rfl⟩ -; exact y_mul_y R Q k l

/-- Canonical polynomial `R`-algebra homomorphism
`dotAlgHom R Q n : MvPolynomial (Fin n) R →ₐ[R] QuiverHeckeAlgebra R Q n` (`X k ↦ y R Q k`). -/
noncomputable def dotAlgHom (n : ℕ) : MvPolynomial (Fin n) R →ₐ[R] QuiverHeckeAlgebra R Q n :=
  (dotSubalgebra R Q n).val.comp (MvPolynomial.aeval fun k : Fin n ↦
    (⟨y R Q k, y_mem_dotSubalgebra R Q k⟩ : dotSubalgebra R Q n))

/-- Definitional unfolding of `dotAlgHom R Q n`. -/
lemma dotAlgHom_def (n : ℕ) :
    dotAlgHom R Q n = (dotSubalgebra R Q n).val.comp (MvPolynomial.aeval fun k : Fin n ↦
      (⟨y R Q k, y_mem_dotSubalgebra R Q k⟩ : dotSubalgebra R Q n)) := (rfl)

/-- `dotAlgHom R Q n` sends `MvPolynomial.X k` to the dot generator `y R Q k`. -/
@[simp, grind =] theorem dotAlgHom_X {n : ℕ} (k : Fin n) :
    dotAlgHom R Q n (MvPolynomial.X k) = y R Q k := by
  change (dotSubalgebra R Q n).val (MvPolynomial.aeval _ (MvPolynomial.X k)) = y R Q k
  rw [MvPolynomial.aeval_X]; rfl

/-- `dotAlgHom R Q n` sends `MvPolynomial.C c` to `algebraMap R (QuiverHeckeAlgebra R Q n) c`. -/
@[grind =] theorem dotAlgHom_C (n : ℕ) (c : R) :
    dotAlgHom R Q n (MvPolynomial.C c) = algebraMap R (QuiverHeckeAlgebra R Q n) c := by
  change (dotSubalgebra R Q n).val (MvPolynomial.aeval _ (MvPolynomial.C c)) = _
  rw [MvPolynomial.aeval_C]; rfl

/-- Uniqueness of `dotAlgHom R Q n` on coordinate generators `MvPolynomial.X k`. -/
theorem dotAlgHom_unique {n : ℕ} (φ : MvPolynomial (Fin n) R →ₐ[R] QuiverHeckeAlgebra R Q n)
    (hX : ∀ k : Fin n, φ (MvPolynomial.X k) = y R Q k) : φ = dotAlgHom R Q n :=
  MvPolynomial.algHom_ext fun k ↦ (hX k).trans (dotAlgHom_X R Q k).symm

/-- Every element in the image of `dotAlgHom R Q n` commutes with `e R Q i`. -/
theorem commute_dotAlgHom_e {n : ℕ} (f : MvPolynomial (Fin n) R) (i : Fin n → I) :
    Commute (dotAlgHom R Q n f) (e R Q i) := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [dotAlgHom_C]; exact Algebra.commutes c (e R Q i)
  | add _ _ hp hq => rw [map_add]; exact hp.add_left hq
  | mul_X p k hp => rw [map_mul, dotAlgHom_X]; exact hp.mul_left (commute_y_e R Q k i)

/-- Weight-sector polynomial dot map `MvPolynomial (Fin n) R →ₗ[R] QuiverHeckeAlgebra R Q n`
sending `f ↦ dotAlgHom R Q n f * e R Q i`. -/
@[expose] noncomputable def dotSectorMap {n : ℕ} (i : Fin n → I) :
    MvPolynomial (Fin n) R →ₗ[R] QuiverHeckeAlgebra R Q n where
  toFun f := dotAlgHom R Q n f * e R Q i
  map_add' f g := by rw [map_add, add_mul]
  map_smul' c f := by rw [map_smul, smul_mul_assoc, RingHom.id_apply]

/-- Definitional unfolding of `dotSectorMap R Q i`. -/
lemma dotSectorMap_def {n : ℕ} (i : Fin n → I) :
    dotSectorMap R Q i = ⟨⟨fun f ↦ dotAlgHom R Q n f * e R Q i, (dotSectorMap R Q i).map_add'⟩,
      (dotSectorMap R Q i).map_smul'⟩ := (rfl)

/-- Evaluation of `dotSectorMap R Q i` on a polynomial `f`. -/
@[simp, grind =] lemma dotSectorMap_apply {n : ℕ} (i : Fin n → I) (f : MvPolynomial (Fin n) R) :
    dotSectorMap R Q i f = dotAlgHom R Q n f * e R Q i := (rfl)

/-- `dotSectorMap R Q i` sends `1` to the weight idempotent `e R Q i`. -/
@[grind =] theorem dotSectorMap_one {n : ℕ} (i : Fin n → I) :
    dotSectorMap R Q i 1 = e R Q i := by rw [dotSectorMap_apply, map_one, one_mul]

/-- `dotSectorMap R Q i` sends `MvPolynomial.X k` to `y R Q k * e R Q i`. -/
@[grind =] theorem dotSectorMap_X {n : ℕ} (i : Fin n → I) (k : Fin n) :
    dotSectorMap R Q i (MvPolynomial.X k) = y R Q k * e R Q i := by
  rw [dotSectorMap_apply, dotAlgHom_X]

/-- Multiplicativity `dotSectorMap R Q i (f * g) = dotSectorMap R Q i f * dotSectorMap R Q i g`
inside the `e(i)`-sector. -/
@[grind =] theorem dotSectorMap_mul {n : ℕ} (i : Fin n → I) (f g : MvPolynomial (Fin n) R) :
    dotSectorMap R Q i (f * g) = dotSectorMap R Q i f * dotSectorMap R Q i g := by
  symm
  rw [dotSectorMap_apply, dotSectorMap_apply, dotSectorMap_apply, map_mul, mul_assoc,
    ← mul_assoc (e R Q i), ← (commute_dotAlgHom_e R Q g i).eq, mul_assoc (dotAlgHom R Q n g),
    e_mul_self, mul_assoc]

end DotDefs

section PolyRepDot

variable (R : Type*) [CommRing R] {I : Type*} [Fintype I] [LinearOrder I]
  (Q : Matrix I I (MvPolynomial (Fin 2) R))
  [NilHecke.IsParameterMatrix (PaperLib.QuiverHecke.varSwap R).toRingHom Q]

/-- `polyRep R Q n` intertwines `dotAlgHom R Q n` with `polyEndMul R I n`. -/
@[simp, grind =] theorem polyRep_dotAlgHom {n : ℕ} (f : MvPolynomial (Fin n) R) :
    polyRep R Q n (dotAlgHom R Q n f) = polyEndMul R I n f := by
  have h : (polyRep R Q n).comp (dotAlgHom R Q n) = polyEndMul R I n :=
    MvPolynomial.algHom_ext fun k ↦ by simp [polyEndY_def]
  exact AlgHom.congr_fun h f

/-- Evaluating `polyRep R Q n (dotSectorMap R Q i f)` on `Pi.single i 1` yields `Pi.single i f`. -/
@[grind =] theorem polyRep_dotSectorMap_single_one {n : ℕ} (i : Fin n → I)
    (f : MvPolynomial (Fin n) R) :
    polyRep R Q n (dotSectorMap R Q i f) (Pi.single i 1) = Pi.single i f := by
  simp [dotSectorMap_apply, mul_apply_eq_comp]

end PolyRepDot

section FaithfulnessAndIdempotents

@[instance_reducible] private noncomputable def fintypeLinearOrder (I : Type*) [Fintype I]
    [DecidableEq I] : LinearOrder I :=
  let eqv := Fintype.equivFin I
  { le a b := eqv a ≤ eqv b, le_refl a := le_refl (eqv a), le_trans _ _ _ := le_trans,
    le_antisymm _ _ hab hba := eqv.injective (le_antisymm hab hba),
    le_total a b := le_total (eqv a) (eqv b),
    toDecidableLE a b := inferInstanceAs (Decidable (eqv a ≤ eqv b)),
    toDecidableEq := inferInstance }

variable {R : Type*} [CommRing R] {I : Type*} [Fintype I] [DecidableEq I]
  {Q : Matrix I I (MvPolynomial (Fin 2) R)}
  [NilHecke.IsParameterMatrix (PaperLib.QuiverHecke.varSwap R).toRingHom Q] {n : ℕ}

variable (R Q) in
/-- Faithfulness of the weight-sector polynomial dot map `dotSectorMap R Q i` for every finite
vertex set `I` and quiver Hecke parameter matrix `Q` (with no linear-order assumption on `I`). -/
theorem dotSectorMap_injective (i : Fin n → I) : Function.Injective (dotSectorMap R Q i) := by
  let _ : LinearOrder I := fintypeLinearOrder I
  intro f g hfg
  have heval := congrArg (fun x ↦ polyRep R Q n x (Pi.single i 1) i) hfg
  simpa only [polyRep_dotSectorMap_single_one R Q i, Pi.single_eq_same] using heval

variable (R Q n) in
/-- Faithfulness of `dotAlgHom R Q n : MvPolynomial (Fin n) R →ₐ[R] QuiverHeckeAlgebra R Q n`
whenever `Fin n → I` is nonempty and
`[NilHecke.IsParameterMatrix (PaperLib.QuiverHecke.varSwap R).toRingHom Q]`. -/
theorem dotAlgHom_injective [Nonempty (Fin n → I)] : Function.Injective (dotAlgHom R Q n) := by
  obtain ⟨i⟩ := ‹Nonempty (Fin n → I)›
  exact fun f g hfg ↦ dotSectorMap_injective R Q i (by simp [dotSectorMap_apply, hfg])

/-- Over `[Nontrivial R]` and
`[NilHecke.IsParameterMatrix (PaperLib.QuiverHecke.varSwap R).toRingHom Q]`,
every weight idempotent `e R Q i` is nonzero in `QuiverHeckeAlgebra R Q n`. -/
theorem e_ne_zero [Nontrivial R] (i : Fin n → I) : e R Q i ≠ 0 := fun h0 ↦
  one_ne_zero <| dotSectorMap_injective R Q i <| by rw [dotSectorMap_one, map_zero, h0]

/-- Over `[Nontrivial R]` and
`[NilHecke.IsParameterMatrix (PaperLib.QuiverHecke.varSwap R).toRingHom Q]`,
`psi R Q r` and `e R Q i` do not commute whenever `i (strand r) ≠ i (strandSucc r)`. -/
theorem not_commute_psi_e_of_ne [Nontrivial R] {r : Fin (n - 1)} {i : Fin n → I}
    (hi : i (strand r) ≠ i (strandSucc r)) : ¬ Commute (psi R Q r) (e R Q i) := fun hcomm ↦ by
  let i' := PaperLib.QuiverHecke.permAct (transposition r) i
  have hii' : i' ≠ i := fun h ↦ hi <| by
    simpa only [i', PaperLib.QuiverHecke.permAct_transposition_apply, transposition_apply_strand,
      eq_comm] using congrArg (fun w : Fin n → I ↦ w (strand r)) h
  have hpsi_i : psi R Q r * e R Q i = 0 := by
    rw [psi_mul_e, ← e_mul_self R Q i', mul_assoc, ← psi_mul_e, hcomm.eq, ← mul_assoc,
      e_mul_e_of_ne R Q hii', zero_mul]
  have hpsi_i' : psi R Q r * e R Q i' = 0 := by
    rw [← e_mul_self R Q i', ← mul_assoc, ← e_mul_psi, ← hcomm.eq, hpsi_i, zero_mul]
  let _ : LinearOrder I := fintypeLinearOrder I
  have hlt_eval {j : Fin n → I} (hj : j (strand r) < j (strandSucc r))
      (hj0 : psi R Q r * e R Q j = 0) : False := by
    have hev := congrArg (fun x ↦
      polyRep R Q n x (Pi.single j 1) (PaperLib.QuiverHecke.permAct (transposition r) j)) hj0
    simp only [map_mul, map_zero, LinearMap.zero_apply, Pi.zero_apply, mul_apply_eq_comp,
      polyRep_e, polyRep_psi, polyEndE_single, ↓reduceIte, polyEndPsi_single_of_lt R Q r hj,
      map_one, Pi.single_eq_same] at hev
    exact one_ne_zero hev
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · exact hlt_eval hlt hpsi_i
  · exact hlt_eval (by
      simpa [i', PaperLib.QuiverHecke.permAct_transposition_apply] using hgt) hpsi_i'

/-- Over `[Nontrivial R]` and
`[NilHecke.IsParameterMatrix (PaperLib.QuiverHecke.varSwap R).toRingHom Q]`,
any weight idempotent `e R Q i` with `i (strand r) ≠ i (strandSucc r)` does not lie in the center
of `QuiverHeckeAlgebra R Q n`. -/
theorem e_notMem_center_of_ne [Nontrivial R] {r : Fin (n - 1)} {i : Fin n → I}
    (hi : i (strand r) ≠ i (strandSucc r)) :
    e R Q i ∉ Subalgebra.center R (QuiverHeckeAlgebra R Q n) :=
  fun hmem ↦ not_commute_psi_e_of_ne hi (Subalgebra.mem_center_iff.mp hmem (psi R Q r))

end FaithfulnessAndIdempotents

section TypeA2Witnesses

/-- Concrete witness: every weight idempotent of the degree-`2` type `A₂` quiver Hecke algebra over
`ℤ` is nonzero. -/
theorem e_typeA2_ne_zero (i : Fin 2 → Fin 2) :
    e ℤ (PaperLib.QuiverHecke.typeA2ParameterMatrix ℤ) i ≠ 0 := by
  let _ := PaperLib.QuiverHecke.isParameterMatrix_typeA2ParameterMatrix (R := ℤ)
  exact e_ne_zero i

/-- Concrete witness: in degree `2` over `ℤ` for type `A₂`, `psi 0` and `e id` do not commute. -/
theorem not_commute_psi_e_typeA2 :
    ¬ Commute (psi ℤ (PaperLib.QuiverHecke.typeA2ParameterMatrix ℤ) (0 : Fin 1))
      (e ℤ (PaperLib.QuiverHecke.typeA2ParameterMatrix ℤ) id) := by
  let _ := PaperLib.QuiverHecke.isParameterMatrix_typeA2ParameterMatrix (R := ℤ)
  exact not_commute_psi_e_of_ne (strand_ne_strandSucc 0)

/-- Concrete witness: in degree `2` over `ℤ` for type `A₂`, `psi 0 * psi 0 * e id ≠ 0`. -/
theorem psi_sq_mul_e_typeA2_ne_zero :
    psi ℤ (PaperLib.QuiverHecke.typeA2ParameterMatrix ℤ) (0 : Fin 1) *
        psi ℤ (PaperLib.QuiverHecke.typeA2ParameterMatrix ℤ) (0 : Fin 1) *
        e ℤ (PaperLib.QuiverHecke.typeA2ParameterMatrix ℤ) id ≠ 0 := fun h0 ↦ by
  let _ := PaperLib.QuiverHecke.isParameterMatrix_typeA2ParameterMatrix (R := ℤ)
  have hev := congrArg
    (fun x ↦ polyRep ℤ (PaperLib.QuiverHecke.typeA2ParameterMatrix ℤ) 2 x (Pi.single id 1) id)
    ((psi_sq_mul_e ℤ (PaperLib.QuiverHecke.typeA2ParameterMatrix ℤ) (0 : Fin 1) id).symm.trans h0)
  rw [show strand (n := 2) (0 : Fin 1) = 0 from Fin.ext (by simp),
    show strandSucc (n := 2) (0 : Fin 1) = 1 from Fin.ext (by simp)] at hev
  simp only [id_eq, PaperLib.QuiverHecke.typeA2ParameterMatrix_zero_one, map_mul, map_add,
    map_zero, PaperLib.QuiverHecke.evalPair_X_zero, PaperLib.QuiverHecke.evalPair_X_one,
    LinearMap.zero_apply, Pi.zero_apply, mul_apply_eq_comp, LinearMap.add_apply, Pi.add_apply,
    polyRep_e, polyRep_y, polyEndE_single, ↓reduceIte, polyEndY_single, mul_one,
    Pi.single_eq_same] at hev
  simpa using congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℤ))) hev

end TypeA2Witnesses

end PaperLib.QuiverHeckeAlgebra
