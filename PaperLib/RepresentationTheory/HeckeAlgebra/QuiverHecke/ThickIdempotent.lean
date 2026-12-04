module

public import PaperLib.RepresentationTheory.HeckeAlgebra.QuiverHecke.PolynomialRepresentation

/-!
# Nil-Hecke Thick Idempotents and Block KLR Embeddings

This module develops the Kostant–Kumar / Khovanov–Lauda–Mackaay–Stošić (KLMS) nil-Hecke thick
idempotent $\varepsilon_m = x^{\delta_m} t_{w_{0,m}} \in \mathrm{NH}_m(\Lambda)$ together with
block embeddings of $\mathrm{NH}_L(\Lambda)$ into weight corners
$e(\mathbf{i}) H_n(\Lambda, Q) e(\mathbf{i})$ of quiver Hecke algebras:

1. **Nil-Hecke thick idempotents (`PaperLib.NilHeckeAlgebra.thickIdemp`)**:
   - `PaperLib.NilHeckeAlgebra.thickIdemp`: $\varepsilon_m = x^{\delta_m} t_{w_{0,m}}$.
   - `PaperLib.NilHeckeAlgebra.isIdempotentElem_thickIdemp`: $\varepsilon_m^2 = \varepsilon_m$.
   - `PaperLib.NilHeckeAlgebra.polyRep_thickIdemp_staircase` and
     `PaperLib.NilHeckeAlgebra.polyRep_thickIdemp_one_of_two_le`: polynomial action on the
     staircase monomial and annihilation of $1$ for $m \ge 2$.
2. **Weight-corner block embeddings (`PaperLib.QuiverHeckeAlgebra.WeightCorner`,
   `PaperLib.QuiverHeckeAlgebra.blockNilHeckeHom`)**:
   - Unital weight-corner algebra `WeightCorner Λ Q i` (`e(i) H_n(Λ, Q) e(i)`).
   - Unital $\Lambda$-algebra homomorphism `blockNilHeckeHom` from `NilHeckeAlgebra Λ L` into
     `WeightCorner Λ Q i` along any contiguous block `[a, a + L)` on which `i` is constant.
   - `PaperLib.QuiverHeckeAlgebra.commute_blockNilHeckeHom`: commutation of disjoint blocks.
   - `PaperLib.QuiverHeckeAlgebra.polyRep_blockNilHeckeHom_single` and
     `PaperLib.QuiverHeckeAlgebra.commute_blockNilHeckeHom_dotAlgHom`: intertwining with
     Rouquier's polynomial representation and commutation with block-invariant dot polynomials.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.NilHeckeAlgebra.thickIdemp`
- `PaperLib.QuiverHeckeAlgebra.WeightCorner`
- `PaperLib.QuiverHeckeAlgebra.blockNilHeckeHom`
- `PaperLib.QuiverHeckeAlgebra.negBlockPolyHom`

## Main results

- `PaperLib.NilHeckeAlgebra.thickIdemp_zero`, `PaperLib.NilHeckeAlgebra.thickIdemp_one`,
  `PaperLib.NilHeckeAlgebra.polyRep_thickIdemp`,
  `PaperLib.NilHeckeAlgebra.isIdempotentElem_thickIdemp`,
  `PaperLib.NilHeckeAlgebra.polyRep_thickIdemp_staircase`,
  `PaperLib.NilHeckeAlgebra.polyRep_thickIdemp_one_of_two_le`
- `PaperLib.QuiverHeckeAlgebra.commute_blockNilHeckeHom`,
  `PaperLib.QuiverHeckeAlgebra.polyRep_blockNilHeckeHom_single`,
  `PaperLib.QuiverHeckeAlgebra.psi_mul_dotAlgHom_of_eq`,
  `PaperLib.QuiverHeckeAlgebra.commute_blockNilHeckeHom_dotAlgHom`

## References

- B. Kostant and S. Kumar, *The nil Hecke ring and cohomology of G/P for a Kac–Moody group G*,
  Adv. Math. **62** (1986), no. 3, 187–237, DOI: `10.1016/0001-8708(86)90101-5`.
- M. Khovanov and A. D. Lauda, *A diagrammatic approach to categorification of quantum groups I*,
  Represent. Theory **13** (2009), 309–347, DOI: `10.1090/s1088-4165-09-00346-x`.
- R. Rouquier, *2-Kac–Moody algebras*, preprint (2008), `arXiv:0812.5023`,
  DOI: `10.48550/arxiv.0812.5023`.
- R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, Algebra Colloq. **19** (2012),
  no. 2, 359–410, DOI: `10.1142/s1005386712000247`.
-/

public section

namespace PaperLib

namespace NilHeckeAlgebra

section ThickIdempotent

/-- The Kostant–Kumar / KLMS thick idempotent
`thickIdemp Λ m = polyHom Λ m (staircaseMonomial Λ m) * tw Λ Fin.revPerm` in
`NilHeckeAlgebra Λ m`. -/
@[expose] noncomputable def thickIdemp (Λ : Type*) [CommRing Λ] (m : ℕ) :
    NilHeckeAlgebra Λ m :=
  polyHom Λ m (PaperLib.MvPolynomial.staircaseMonomial Λ m) *
    tw Λ (Fin.revPerm : Equiv.Perm (Fin m))

/-- Definitional unfolding of `PaperLib.NilHeckeAlgebra.thickIdemp`. -/
theorem thickIdemp_def (Λ : Type*) [CommRing Λ] (m : ℕ) :
    thickIdemp Λ m =
      polyHom Λ m (PaperLib.MvPolynomial.staircaseMonomial Λ m) *
        tw Λ (Fin.revPerm : Equiv.Perm (Fin m)) := rfl

/-- At `m = 0`, `thickIdemp Λ 0 = 1`. -/
@[simp, grind =]
theorem thickIdemp_zero (Λ : Type*) [CommRing Λ] :
    thickIdemp Λ 0 = 1 := by
  have hrev : (Fin.revPerm : Equiv.Perm (Fin 0)) = 1 := Subsingleton.elim _ _
  simp [thickIdemp_def, hrev, tw_one]

/-- At `m = 1`, `thickIdemp Λ 1 = 1`. -/
@[simp, grind =]
theorem thickIdemp_one (Λ : Type*) [CommRing Λ] :
    thickIdemp Λ 1 = 1 := by
  have hrev : (Fin.revPerm : Equiv.Perm (Fin 1)) = 1 := Subsingleton.elim _ _
  simp [thickIdemp_def, hrev, tw_one]

/-- Polynomial representation action of `thickIdemp Λ m`. -/
theorem polyRep_thickIdemp (Λ : Type*) [CommRing Λ] (m : ℕ)
    (f : MvPolynomial (Fin m) Λ) :
    polyRep Λ m (thickIdemp Λ m) f =
      PaperLib.MvPolynomial.staircaseMonomial Λ m *
        PaperLib.MvPolynomial.permDividedDiff Λ (Fin.revPerm : Equiv.Perm (Fin m)) f := by
  rw [thickIdemp_def, map_mul, mul_apply_eq_comp, polyRep_polyHom, polyRep_tw]
  rfl

private lemma prod_adjDividedDiff_mul_of_inv {Λ : Type*} [CommRing Λ] {m : ℕ}
    (ω : List (Fin (m - 1))) {g : MvPolynomial (Fin m) Λ}
    (hg : ∀ r ∈ ω, MvPolynomial.rename (TauCeti.BraidGroup.transposition r) g = g)
    (h : MvPolynomial (Fin m) Λ) :
    ((ω.map (PaperLib.MvPolynomial.adjDividedDiff Λ)).prod) (g * h) =
      g * ((ω.map (PaperLib.MvPolynomial.adjDividedDiff Λ)).prod) h := by
  induction ω with
  | nil => simp
  | cons r t ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [ih (fun s hs ↦ hg s (List.mem_cons_of_mem r hs)),
      PaperLib.MvPolynomial.adjDividedDiff_apply]
    have hrg : MvPolynomial.rename (Equiv.swap (TauCeti.BraidGroup.strand r)
        (TauCeti.BraidGroup.strandSucc r)) g = g := by
      simpa [TauCeti.BraidGroup.transposition_eq_swap] using hg r List.mem_cons_self
    exact PaperLib.MvPolynomial.swapDividedDiff_mul_of_rename_swap_eq _ hrg _

/-- The nil-Hecke thick idempotent `thickIdemp Λ m` is idempotent in `NilHeckeAlgebra Λ m`. -/
theorem isIdempotentElem_thickIdemp (Λ : Type*) [CommRing Λ] (m : ℕ) :
    IsIdempotentElem (thickIdemp Λ m) := by
  change thickIdemp Λ m * thickIdemp Λ m = thickIdemp Λ m
  apply polyRep_injective Λ m
  refine LinearMap.ext fun f ↦ ?_
  rw [map_mul, mul_apply_eq_comp, polyRep_thickIdemp, polyRep_thickIdemp]
  set g := PaperLib.MvPolynomial.permDividedDiff Λ (Fin.revPerm : Equiv.Perm (Fin m)) f
  have hinv : ∀ r : Fin (m - 1),
      MvPolynomial.rename (TauCeti.BraidGroup.transposition r) g = g := by
    intro r
    have hlt : (TauCeti.permCoxeterSystem m).length
        (TauCeti.BraidGroup.transposition r * Fin.revPerm) <
        (TauCeti.permCoxeterSystem m).length (TauCeti.BraidGroup.transposition r) +
          (TauCeti.permCoxeterSystem m).length (Fin.revPerm : Equiv.Perm (Fin m)) := by
      have hmax := (PaperLib.MvPolynomial.isLongest_permCoxeterSystem_revPerm m).length_le
        (TauCeti.BraidGroup.transposition r * Fin.revPerm)
      have htr : (TauCeti.permCoxeterSystem m).length (TauCeti.BraidGroup.transposition r) = 1 := by
        simpa using (TauCeti.permCoxeterSystem m).length_simple r
      omega
    have hmul0 := PaperLib.MvPolynomial.permDividedDiff_mul_eq_zero_of_length_lt (R := Λ) hlt
    have h0 : PaperLib.MvPolynomial.adjDividedDiff Λ r g = 0 := by
      have h1 := congrArg (fun T : Module.End Λ (MvPolynomial (Fin m) Λ) ↦ T f) hmul0
      simpa [mul_apply_eq_comp, PaperLib.MvPolynomial.permDividedDiff_transposition, g] using h1
    rw [TauCeti.BraidGroup.transposition_eq_swap]
    exact (PaperLib.MvPolynomial.swapDividedDiff_eq_zero_iff
      (TauCeti.BraidGroup.strand_ne_strandSucc r)).mp h0
  obtain ⟨ω, hω_red, hω_prod⟩ :=
    (TauCeti.permCoxeterSystem m).exists_isReduced (Fin.revPerm : Equiv.Perm (Fin m))
  have hrev_eq : PaperLib.MvPolynomial.permDividedDiff Λ (Fin.revPerm : Equiv.Perm (Fin m)) =
      (ω.map (PaperLib.MvPolynomial.adjDividedDiff Λ)).prod := by
    rw [hω_prod, PaperLib.MvPolynomial.permDividedDiff_wordProd hω_red]
  rw [mul_comm (PaperLib.MvPolynomial.staircaseMonomial Λ m) g, hrev_eq,
    prod_adjDividedDiff_mul_of_inv ω (fun r _ ↦ hinv r), ← hrev_eq,
    PaperLib.MvPolynomial.permDividedDiff_revPerm_staircaseMonomial, mul_one, mul_comm]

/-- `thickIdemp Λ m` fixes the staircase monomial `staircaseMonomial Λ m`. -/
@[simp, grind =]
theorem polyRep_thickIdemp_staircase (Λ : Type*) [CommRing Λ] (m : ℕ) :
    polyRep Λ m (thickIdemp Λ m) (PaperLib.MvPolynomial.staircaseMonomial Λ m) =
      PaperLib.MvPolynomial.staircaseMonomial Λ m := by
  rw [polyRep_thickIdemp, PaperLib.MvPolynomial.permDividedDiff_revPerm_staircaseMonomial, mul_one]

/-- For `m ≥ 2`, `thickIdemp Λ m` annihilates the constant polynomial `1`. -/
theorem polyRep_thickIdemp_one_of_two_le (Λ : Type*) [CommRing Λ] {m : ℕ} (hm : 2 ≤ m) :
    polyRep Λ m (thickIdemp Λ m) 1 = 0 := by
  rw [polyRep_thickIdemp]
  have hdeg : (1 : MvPolynomial (Fin m) Λ).totalDegree <
      (TauCeti.permCoxeterSystem m).length (Fin.revPerm : Equiv.Perm (Fin m)) := by
    rw [MvPolynomial.totalDegree_one, PaperLib.MvPolynomial.permCoxeterSystem_length_revPerm,
      Nat.choose_two_right]
    have hm1 : 1 ≤ m - 1 := by omega
    have hmul : 2 ≤ m * (m - 1) := by nlinarith
    omega
  rw [PaperLib.MvPolynomial.permDividedDiff_eq_zero_of_totalDegree_lt hdeg, mul_zero]

end ThickIdempotent

end NilHeckeAlgebra

namespace QuiverHeckeAlgebra

section WeightCorner

/-- The unital weight-corner algebra `e(i) H_n(Λ, Q) e(i)` inside `QuiverHeckeAlgebra Λ Q n`. -/
@[ext]
structure WeightCorner (Λ : Type*) [CommRing Λ] {V : Type*} [Fintype V] [DecidableEq V]
    (Q : Matrix V V (MvPolynomial (Fin 2) Λ)) {n : ℕ} (i : Fin n → V) where
  /-- Underlying element of `QuiverHeckeAlgebra Λ Q n`. -/
  val : QuiverHeckeAlgebra Λ Q n
  /-- Left absorption by `e Λ Q i`. -/
  e_mul : e Λ Q i * val = val
  /-- Right absorption by `e Λ Q i`. -/
  mul_e : val * e Λ Q i = val

namespace WeightCorner

variable {Λ : Type*} [CommRing Λ] {V : Type*} [Fintype V] [DecidableEq V]
  {Q : Matrix V V (MvPolynomial (Fin 2) Λ)} {n : ℕ} {i : Fin n → V}

noncomputable instance instZero : Zero (WeightCorner Λ Q i) :=
  ⟨⟨0, mul_zero _, zero_mul _⟩⟩

noncomputable instance instOne : One (WeightCorner Λ Q i) :=
  ⟨⟨e Λ Q i, e_mul_self Λ Q i, e_mul_self Λ Q i⟩⟩

noncomputable instance instAdd : Add (WeightCorner Λ Q i) :=
  ⟨fun x y ↦ ⟨x.val + y.val, by rw [mul_add, x.e_mul, y.e_mul],
    by rw [add_mul, x.mul_e, y.mul_e]⟩⟩

noncomputable instance instNeg : Neg (WeightCorner Λ Q i) :=
  ⟨fun x ↦ ⟨-x.val, by rw [mul_neg, x.e_mul], by rw [neg_mul, x.mul_e]⟩⟩

noncomputable instance instSub : Sub (WeightCorner Λ Q i) :=
  ⟨fun x y ↦ ⟨x.val - y.val, by rw [mul_sub, x.e_mul, y.e_mul],
    by rw [sub_mul, x.mul_e, y.mul_e]⟩⟩

noncomputable instance instMul : Mul (WeightCorner Λ Q i) :=
  ⟨fun x y ↦ ⟨x.val * y.val, by rw [← mul_assoc, x.e_mul], by rw [mul_assoc, y.mul_e]⟩⟩

noncomputable instance instSMul : SMul Λ (WeightCorner Λ Q i) :=
  ⟨fun r x ↦ ⟨r • x.val, by rw [mul_smul_comm, x.e_mul], by rw [smul_mul_assoc, x.mul_e]⟩⟩

noncomputable instance instRing : Ring (WeightCorner Λ Q i) where
  add_assoc a b c := WeightCorner.ext (add_assoc a.val b.val c.val)
  zero_add a := WeightCorner.ext (zero_add a.val)
  add_zero a := WeightCorner.ext (add_zero a.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := WeightCorner.ext (neg_add_cancel a.val)
  add_comm a b := WeightCorner.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := WeightCorner.ext (sub_eq_add_neg a.val b.val)
  mul_assoc a b c := WeightCorner.ext (mul_assoc a.val b.val c.val)
  one_mul a := WeightCorner.ext a.e_mul
  mul_one a := WeightCorner.ext a.mul_e
  zero_mul a := WeightCorner.ext (zero_mul a.val)
  mul_zero a := WeightCorner.ext (mul_zero a.val)
  left_distrib a b c := WeightCorner.ext (left_distrib a.val b.val c.val)
  right_distrib a b c := WeightCorner.ext (right_distrib a.val b.val c.val)

noncomputable instance instAlgebra : Algebra Λ (WeightCorner Λ Q i) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap Λ (QuiverHeckeAlgebra Λ Q n) r * e Λ Q i,
        by rw [← mul_assoc, ← Algebra.commutes, mul_assoc, e_mul_self],
        by rw [mul_assoc, e_mul_self]⟩
      map_one' := WeightCorner.ext (by
        change algebraMap Λ _ 1 * e Λ Q i = e Λ Q i
        simp)
      map_mul' := fun r s ↦ WeightCorner.ext (by
        change algebraMap Λ _ (r * s) * e Λ Q i =
          (algebraMap Λ _ r * e Λ Q i) * (algebraMap Λ _ s * e Λ Q i)
        rw [map_mul, ← mul_assoc (algebraMap Λ _ r * e Λ Q i),
          mul_assoc (algebraMap Λ _ r) (e Λ Q i), ← Algebra.commutes s (e Λ Q i),
          ← mul_assoc (algebraMap Λ _ r), mul_assoc _ (e Λ Q i) (e Λ Q i), e_mul_self, mul_assoc])
      map_zero' := WeightCorner.ext (by
        change algebraMap Λ _ 0 * e Λ Q i = 0
        simp)
      map_add' := fun r s ↦ WeightCorner.ext (by
        change algebraMap Λ _ (r + s) * e Λ Q i =
          algebraMap Λ _ r * e Λ Q i + algebraMap Λ _ s * e Λ Q i
        rw [map_add, add_mul]) }
  commutes' r x := WeightCorner.ext (by
    change (algebraMap Λ _ r * e Λ Q i) * x.val = x.val * (algebraMap Λ _ r * e Λ Q i)
    rw [mul_assoc, x.e_mul, ← mul_assoc x.val, ← Algebra.commutes r x.val, mul_assoc, x.mul_e])
  smul_def' r x := WeightCorner.ext (by
    change r • x.val = ((algebraMap Λ (QuiverHeckeAlgebra Λ Q n) r * e Λ Q i) * x.val)
    rw [mul_assoc, x.e_mul, Algebra.smul_def])

/-- Underlying value of `algebraMap Λ (WeightCorner Λ Q i) c`. -/
@[simp, grind =] lemma val_algebraMap (c : Λ) :
    (algebraMap Λ (WeightCorner Λ Q i) c).val =
      algebraMap Λ (QuiverHeckeAlgebra Λ Q n) c * e Λ Q i := rfl

/-- Underlying value of `1 : WeightCorner Λ Q i` is `e Λ Q i`. -/
@[simp, grind =] lemma val_one : (1 : WeightCorner Λ Q i).val = e Λ Q i := rfl

/-- Underlying value of `0 : WeightCorner Λ Q i` is `0`. -/
@[simp, grind =] lemma val_zero : (0 : WeightCorner Λ Q i).val = 0 := rfl

/-- Underlying value of a product in `WeightCorner Λ Q i`. -/
@[simp, grind =] lemma val_mul (x y : WeightCorner Λ Q i) : (x * y).val = x.val * y.val := rfl

/-- Underlying value of a sum in `WeightCorner Λ Q i`. -/
@[simp, grind =] lemma val_add (x y : WeightCorner Λ Q i) : (x + y).val = x.val + y.val := rfl

/-- Underlying value of a difference in `WeightCorner Λ Q i`. -/
@[simp, grind =] lemma val_sub (x y : WeightCorner Λ Q i) : (x - y).val = x.val - y.val := rfl

end WeightCorner

end WeightCorner

section BlockEmbedding

private lemma block_strand_val {n a L : ℕ} (haL : a + L ≤ n) (r : Fin (L - 1)) :
    TauCeti.BraidGroup.strand (⟨a + r.val, by omega⟩ : Fin (n - 1)) =
      ⟨a + (TauCeti.BraidGroup.strand r).val, by omega⟩ := by
  ext; simp [TauCeti.BraidGroup.val_strand]

private lemma block_strandSucc_val {n a L : ℕ} (haL : a + L ≤ n) (r : Fin (L - 1)) :
    TauCeti.BraidGroup.strandSucc (⟨a + r.val, by omega⟩ : Fin (n - 1)) =
      ⟨a + (TauCeti.BraidGroup.strandSucc r).val, by omega⟩ := by
  ext; simp [TauCeti.BraidGroup.val_strandSucc]; omega

private lemma block_i_strand {V : Type*} {n a L : ℕ} (haL : a + L ≤ n) {i : Fin n → V}
    {v : V} (hconst : ∀ j : Fin L, i ⟨a + j.val, by omega⟩ = v) (r : Fin (L - 1)) :
    i (TauCeti.BraidGroup.strand (⟨a + r.val, by omega⟩ : Fin (n - 1))) = v := by
  have hs : TauCeti.BraidGroup.strand (⟨a + r.val, by omega⟩ : Fin (n - 1)) =
      ⟨a + r.val, by omega⟩ := by
    ext; simp [TauCeti.BraidGroup.val_strand]
  rw [hs]; exact hconst ⟨r.val, by omega⟩

private lemma block_i_strandSucc {V : Type*} {n a L : ℕ} (haL : a + L ≤ n) {i : Fin n → V}
    {v : V} (hconst : ∀ j : Fin L, i ⟨a + j.val, by omega⟩ = v) (r : Fin (L - 1)) :
    i (TauCeti.BraidGroup.strandSucc (⟨a + r.val, by omega⟩ : Fin (n - 1))) = v := by
  have hs : TauCeti.BraidGroup.strandSucc (⟨a + r.val, by omega⟩ : Fin (n - 1)) =
      ⟨a + (r.val + 1), by omega⟩ := by
    ext; simp [TauCeti.BraidGroup.val_strandSucc]; omega
  rw [hs]; exact hconst ⟨r.val + 1, by omega⟩

private lemma block_psi_comm_e {Λ : Type*} [CommRing Λ] {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V (MvPolynomial (Fin 2) Λ)} {n a L : ℕ} (haL : a + L ≤ n) {i : Fin n → V}
    {v : V} (hconst : ∀ j : Fin L, i ⟨a + j.val, by omega⟩ = v) (r : Fin (L - 1)) :
    psi Λ Q (⟨a + r.val, by omega⟩ : Fin (n - 1)) * e Λ Q i =
      e Λ Q i * psi Λ Q (⟨a + r.val, by omega⟩ : Fin (n - 1)) := by
  let r' : Fin (n - 1) := ⟨a + r.val, by omega⟩
  have hfix : QuiverHecke.permAct (TauCeti.BraidGroup.transposition r') i = i := by
    rw [TauCeti.BraidGroup.transposition_eq_swap]
    exact QuiverHecke.permAct_swap_eq_self
      ((block_i_strand haL hconst r).trans (block_i_strandSucc haL hconst r).symm)
  simpa [r', hfix] using psi_mul_e Λ Q r' i

private lemma mul_e_mul_e {Λ : Type*} [CommRing Λ] {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V (MvPolynomial (Fin 2) Λ)} {n : ℕ} {i : Fin n → V}
    {x y : QuiverHeckeAlgebra Λ Q n} (hy : y * e Λ Q i = e Λ Q i * y) :
    (x * e Λ Q i) * (y * e Λ Q i) = x * y * e Λ Q i := by
  rw [mul_assoc, ← mul_assoc (e Λ Q i) y, ← hy, mul_assoc y, e_mul_self, ← mul_assoc]

private lemma block_psi_sq {Λ : Type*} [CommRing Λ] {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V (MvPolynomial (Fin 2) Λ)}
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {n a L : ℕ} (haL : a + L ≤ n)
    {i : Fin n → V} {v : V} (hconst : ∀ j : Fin L, i ⟨a + j.val, by omega⟩ = v)
    (r : Fin (L - 1)) :
    (psi Λ Q ⟨a + r.val, by omega⟩ * e Λ Q i) * (psi Λ Q ⟨a + r.val, by omega⟩ * e Λ Q i) = 0 := by
  rw [mul_e_mul_e (block_psi_comm_e haL hconst r), psi_sq_mul_e,
    block_i_strand haL hconst r, block_i_strandSucc haL hconst r,
    NilHecke.IsParameterMatrix.apply_self (QuiverHecke.varSwap Λ).toRingHom Q v,
    map_zero, zero_mul]

private lemma block_psi_braid {Λ : Type*} [CommRing Λ] {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V (MvPolynomial (Fin 2) Λ)}
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {n a L : ℕ} (haL : a + L ≤ n)
    {i : Fin n → V} {v : V} (hconst : ∀ j : Fin L, i ⟨a + j.val, by omega⟩ = v)
    (r s : Fin (L - 1)) :
    ((CoxeterSystem.braidWord (CoxeterMatrix.A (L - 1)) r s).map
        (fun t : Fin (L - 1) ↦
          (⟨psi Λ Q ⟨a + t.val, by omega⟩ * e Λ Q i,
            by rw [← mul_assoc, ← block_psi_comm_e haL hconst t, mul_assoc, e_mul_self],
            by rw [mul_assoc, e_mul_self]⟩ : WeightCorner Λ Q i))).prod =
      ((CoxeterSystem.braidWord (CoxeterMatrix.A (L - 1)) s r).map
        (fun t : Fin (L - 1) ↦
          (⟨psi Λ Q ⟨a + t.val, by omega⟩ * e Λ Q i,
            by rw [← mul_assoc, ← block_psi_comm_e haL hconst t, mul_assoc, e_mul_self],
            by rw [mul_assoc, e_mul_self]⟩ : WeightCorner Λ Q i))).prod := by
  let ft : Fin (L - 1) → WeightCorner Λ Q i := fun t ↦
    ⟨psi Λ Q ⟨a + t.val, by omega⟩ * e Λ Q i,
      by rw [← mul_assoc, ← block_psi_comm_e haL hconst t, mul_assoc, e_mul_self],
      by rw [mul_assoc, e_mul_self]⟩
  have hstep : ∀ (u : Fin (L - 2)),
      ft ⟨u.val + 1, by omega⟩ * ft ⟨u.val, by omega⟩ * ft ⟨u.val + 1, by omega⟩ =
        ft ⟨u.val, by omega⟩ * ft ⟨u.val + 1, by omega⟩ * ft ⟨u.val, by omega⟩ := by
    intro u
    apply WeightCorner.ext
    let u' : Fin (n - 2) := ⟨a + u.val, by omega⟩
    have hL : (⟨a + u.val, by omega⟩ : Fin (n - 1)) = QuiverHecke.braidLeftIdx u' := by
      ext; simp [u', QuiverHecke.val_braidLeftIdx]
    have hR : (⟨a + (u.val + 1), by omega⟩ : Fin (n - 1)) = QuiverHecke.braidRightIdx u' := by
      ext; simp [u', QuiverHecke.val_braidRightIdx]; omega
    have h0 : i (QuiverHecke.braidStrand0 u') = v := by
      have hs : QuiverHecke.braidStrand0 u' = ⟨a + u.val, by omega⟩ := by
        ext; simp [u', QuiverHecke.val_braidStrand0]
      rw [hs]; exact hconst ⟨u.val, by omega⟩
    have h1 : i (QuiverHecke.braidStrand1 u') = v := by
      have hs : QuiverHecke.braidStrand1 u' = ⟨a + (u.val + 1), by omega⟩ := by
        ext; simp [u', QuiverHecke.val_braidStrand1]; omega
      rw [hs]; exact hconst ⟨u.val + 1, by omega⟩
    have h2 : i (QuiverHecke.braidStrand2 u') = v := by
      have hs : QuiverHecke.braidStrand2 u' = ⟨a + (u.val + 2), by omega⟩ := by
        ext; simp [u', QuiverHecke.val_braidStrand2]; omega
      rw [hs]; exact hconst ⟨u.val + 2, by omega⟩
    have hrel := psi_braid_mul_e Λ Q u' i
    rw [h0, h1, h2] at hrel
    simp only [↓reduceIte, QuiverHecke.braidDiffMatrix_apply,
      NilHecke.IsParameterMatrix.apply_self (QuiverHecke.varSwap Λ).toRingHom Q v,
      map_zero, zero_mul] at hrel
    have heq := sub_eq_zero.mp (by rwa [sub_mul] at hrel)
    have hcL := block_psi_comm_e (Q := Q) haL hconst ⟨u.val, by omega⟩
    have hcR := block_psi_comm_e (Q := Q) haL hconst ⟨u.val + 1, by omega⟩
    change ((psi Λ Q _ * e Λ Q i) * (psi Λ Q _ * e Λ Q i)) * (psi Λ Q _ * e Λ Q i) =
      ((psi Λ Q _ * e Λ Q i) * (psi Λ Q _ * e Λ Q i)) * (psi Λ Q _ * e Λ Q i)
    rw [mul_e_mul_e hcL, mul_e_mul_e hcR, mul_e_mul_e hcR, mul_e_mul_e hcL]
    simpa only [hL, hR] using heq
  by_cases hrs : r = s
  · subst hrs; rfl
  · by_cases hadj : (r : ℕ) + 1 = s ∨ (s : ℕ) + 1 = r
    · rw [CoxeterSystem.braidWord, TauCeti.coxeterMatrixA_eq_three hadj,
        CoxeterSystem.braidWord, TauCeti.coxeterMatrixA_eq_three hadj.symm,
        TauCeti.prod_map_alternatingWord_three, TauCeti.prod_map_alternatingWord_three]
      change ft s * ft r * ft s = ft r * ft s * ft r
      rcases hadj with h1 | h2
      · let w : Fin (L - 2) := ⟨r.val, by have := s.isLt; omega⟩
        have hr : r = ⟨w.val, by omega⟩ := Fin.ext rfl
        have hs : s = ⟨w.val + 1, by omega⟩ := Fin.ext h1.symm
        have hw := hstep w
        rwa [← hr, ← hs] at hw
      · let w : Fin (L - 2) := ⟨s.val, by have := r.isLt; omega⟩
        have hs : s = ⟨w.val, by omega⟩ := Fin.ext rfl
        have hr : r = ⟨w.val + 1, by omega⟩ := Fin.ext h2.symm
        have hw := (hstep w).symm
        rwa [← hr, ← hs] at hw
    · have hdist : (r : ℕ) + 2 ≤ s ∨ (s : ℕ) + 2 ≤ r := by
        have hne : (r : ℕ) ≠ s := fun h ↦ hrs (Fin.ext h)
        omega
      rw [CoxeterSystem.braidWord, TauCeti.coxeterMatrixA_eq_two hdist,
        CoxeterSystem.braidWord, TauCeti.coxeterMatrixA_eq_two hdist.symm,
        TauCeti.prod_map_alternatingWord_two, TauCeti.prod_map_alternatingWord_two]
      apply WeightCorner.ext
      change (psi Λ Q _ * e Λ Q i) * (psi Λ Q _ * e Λ Q i) =
        (psi Λ Q _ * e Λ Q i) * (psi Λ Q _ * e Λ Q i)
      rw [mul_e_mul_e (block_psi_comm_e haL hconst s),
        mul_e_mul_e (block_psi_comm_e haL hconst r),
        psi_mul_psi_of_distant Λ Q]
      simpa only [Fin.val_mk] using (by
        rcases hdist with h | h
        · left; omega
        · right; omega : (a + r.val) + 2 ≤ a + s.val ∨ (a + s.val) + 2 ≤ a + r.val)

private lemma block_psi_y_rel {Λ : Type*} [CommRing Λ] {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V (MvPolynomial (Fin 2) Λ)} {n a L : ℕ} (haL : a + L ≤ n) {i : Fin n → V}
    {v : V} (hconst : ∀ j : Fin L, i ⟨a + j.val, by omega⟩ = v) (r : Fin (L - 1)) :
    (psi Λ Q ⟨a + r.val, by omega⟩ * e Λ Q i) *
        (-y Λ Q ⟨a + (TauCeti.BraidGroup.strand r).val, by omega⟩ * e Λ Q i) -
      (-y Λ Q ⟨a + (TauCeti.BraidGroup.strandSucc r).val, by omega⟩ * e Λ Q i) *
        (psi Λ Q ⟨a + r.val, by omega⟩ * e Λ Q i) = e Λ Q i := by
  let r' : Fin (n - 1) := ⟨a + r.val, by omega⟩
  have hrel := psi_y_sub_mul_e Λ Q r' (TauCeti.BraidGroup.strand r') i
  rw [block_i_strand haL hconst r, block_i_strandSucc haL hconst r,
    TauCeti.BraidGroup.transposition_apply_strand] at hrel
  simp only [↓reduceIte] at hrel
  rw [← block_strand_val haL r, ← block_strandSucc_val haL r]
  simp only [neg_mul, mul_neg]
  rw [mul_e_mul_e (y_mul_e Λ Q _ i), mul_e_mul_e (block_psi_comm_e haL hconst r),
    sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  have hneg := congrArg Neg.neg hrel
  rw [sub_mul, neg_sub, neg_neg] at hneg
  exact hneg

private lemma block_y_psi_rel {Λ : Type*} [CommRing Λ] {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V (MvPolynomial (Fin 2) Λ)} {n a L : ℕ} (haL : a + L ≤ n) {i : Fin n → V}
    {v : V} (hconst : ∀ j : Fin L, i ⟨a + j.val, by omega⟩ = v) (r : Fin (L - 1)) :
    (-y Λ Q ⟨a + (TauCeti.BraidGroup.strand r).val, by omega⟩ * e Λ Q i) *
        (psi Λ Q ⟨a + r.val, by omega⟩ * e Λ Q i) -
      (psi Λ Q ⟨a + r.val, by omega⟩ * e Λ Q i) *
        (-y Λ Q ⟨a + (TauCeti.BraidGroup.strandSucc r).val, by omega⟩ * e Λ Q i) = e Λ Q i := by
  let r' : Fin (n - 1) := ⟨a + r.val, by omega⟩
  have hrel := psi_y_sub_mul_e Λ Q r' (TauCeti.BraidGroup.strandSucc r') i
  rw [block_i_strand haL hconst r, block_i_strandSucc haL hconst r,
    TauCeti.BraidGroup.transposition_apply_strandSucc] at hrel
  simp only [↓reduceIte, (TauCeti.BraidGroup.strand_ne_strandSucc r').symm] at hrel
  rw [← block_strand_val haL r, ← block_strandSucc_val haL r]
  simp only [neg_mul, mul_neg]
  rw [mul_e_mul_e (block_psi_comm_e haL hconst r), mul_e_mul_e (y_mul_e Λ Q _ i),
    sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  simpa [sub_mul] using hrel

private lemma block_psi_y_comm_of_ne {Λ : Type*} [CommRing Λ] {V : Type*} [Fintype V]
    [DecidableEq V] {Q : Matrix V V (MvPolynomial (Fin 2) Λ)} {n a₁ L₁ a₂ L₂ : ℕ}
    (h₁ : a₁ + L₁ ≤ n) (_h₂ : a₂ + L₂ ≤ n) {i : Fin n → V} {v : V}
    (hc₁ : ∀ j : Fin L₁, i ⟨a₁ + j.val, by omega⟩ = v)
    (r : Fin (L₁ - 1)) (j : Fin L₂)
    (hne₁ : (a₂ + j.val : ℕ) ≠ a₁ + r.val)
    (hne₂ : (a₂ + j.val : ℕ) ≠ a₁ + r.val + 1) :
    (psi Λ Q ⟨a₁ + r.val, by omega⟩ * e Λ Q i) * (-y Λ Q ⟨a₂ + j.val, by omega⟩ * e Λ Q i) =
      (-y Λ Q ⟨a₂ + j.val, by omega⟩ * e Λ Q i) * (psi Λ Q ⟨a₁ + r.val, by omega⟩ * e Λ Q i) := by
  let r' : Fin (n - 1) := ⟨a₁ + r.val, by omega⟩
  let j' : Fin n := ⟨a₂ + j.val, by omega⟩
  have h1 : j' ≠ TauCeti.BraidGroup.strand r' := by
    intro h; apply hne₁; simpa [j', r', TauCeti.BraidGroup.val_strand] using congrArg Fin.val h
  have h2 : j' ≠ TauCeti.BraidGroup.strandSucc r' := by
    intro h; apply hne₂
    simpa [j', r', TauCeti.BraidGroup.val_strandSucc] using congrArg Fin.val h
  have hfix : TauCeti.BraidGroup.transposition r' j' = j' := by
    rw [TauCeti.BraidGroup.transposition_eq_swap]
    exact Equiv.swap_apply_of_ne_of_ne h1 h2
  have hrel := psi_y_sub_mul_e Λ Q r' j' i
  rw [hfix, ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h2), ite_self, sub_mul] at hrel
  have hcomm := sub_eq_zero.mp hrel
  simp only [neg_mul, mul_neg]
  rw [mul_e_mul_e (y_mul_e Λ Q _ i), mul_e_mul_e (block_psi_comm_e h₁ hc₁ r), hcomm]

/-- Unital `Λ`-algebra homomorphism embedding `NilHeckeAlgebra Λ L` into the weight corner
`WeightCorner Λ Q i` along a contiguous block `[a, a + L)` on which `i` takes constant residue
`v`. -/
noncomputable def blockNilHeckeHom {Λ : Type*} [CommRing Λ] {V : Type*} [Fintype V]
    [DecidableEq V] {Q : Matrix V V (MvPolynomial (Fin 2) Λ)}
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {n a L : ℕ} (haL : a + L ≤ n)
    {i : Fin n → V} {v : V} (hconst : ∀ j : Fin L, i ⟨a + j.val, by omega⟩ = v) :
    NilHeckeAlgebra Λ L →ₐ[Λ] WeightCorner Λ Q i :=
  NilHeckeAlgebra.lift
    (fun j ↦ ⟨-y Λ Q ⟨a + j.val, by omega⟩ * e Λ Q i,
      by simp only [neg_mul]; rw [mul_neg, ← mul_assoc (e Λ Q i), ← y_mul_e, mul_assoc,
        e_mul_self],
      by rw [mul_assoc, e_mul_self]⟩)
    (fun r ↦ ⟨psi Λ Q ⟨a + r.val, by omega⟩ * e Λ Q i,
      by rw [← mul_assoc, ← block_psi_comm_e haL hconst r, mul_assoc, e_mul_self],
      by rw [mul_assoc, e_mul_self]⟩)
    (fun j k ↦ WeightCorner.ext (by
      change (-y Λ Q _ * e Λ Q i) * (-y Λ Q _ * e Λ Q i) =
        (-y Λ Q _ * e Λ Q i) * (-y Λ Q _ * e Λ Q i)
      simp only [neg_mul, mul_neg, neg_neg]
      rw [mul_e_mul_e (y_mul_e Λ Q _ i), mul_e_mul_e (y_mul_e Λ Q _ i), y_mul_y]))
    (fun r ↦ WeightCorner.ext (block_psi_sq haL hconst r))
    (fun r s ↦ block_psi_braid haL hconst r s)
    (fun r ↦ WeightCorner.ext (block_psi_y_rel haL hconst r))
    (fun r ↦ WeightCorner.ext (block_y_psi_rel haL hconst r))
    (fun r j hj₁ hj₂ ↦ WeightCorner.ext (by
      have hne₁ : (a + j.val : ℕ) ≠ a + r.val := by
        intro h; apply hj₁; ext; simp [TauCeti.BraidGroup.val_strand]; omega
      have hne₂ : (a + j.val : ℕ) ≠ a + r.val + 1 := by
        intro h; apply hj₂; ext; simp [TauCeti.BraidGroup.val_strandSucc]; omega
      exact block_psi_y_comm_of_ne haL haL hconst r j hne₁ hne₂))

/-- Image of `NilHeckeAlgebra.x Λ j` under `blockNilHeckeHom`. -/
@[simp, grind =]
lemma blockNilHeckeHom_x {Λ : Type*} [CommRing Λ] {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V (MvPolynomial (Fin 2) Λ)}
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {n a L : ℕ} (haL : a + L ≤ n)
    {i : Fin n → V} {v : V} (hconst : ∀ j : Fin L, i ⟨a + j.val, by omega⟩ = v) (j : Fin L) :
    (blockNilHeckeHom haL hconst (NilHeckeAlgebra.x Λ j)).val =
      -y Λ Q ⟨a + j.val, by omega⟩ * e Λ Q i := by
  simp [blockNilHeckeHom]

/-- Image of `NilHeckeAlgebra.t Λ r` under `blockNilHeckeHom`. -/
@[simp, grind =]
lemma blockNilHeckeHom_t {Λ : Type*} [CommRing Λ] {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V (MvPolynomial (Fin 2) Λ)}
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {n a L : ℕ} (haL : a + L ≤ n)
    {i : Fin n → V} {v : V} (hconst : ∀ j : Fin L, i ⟨a + j.val, by omega⟩ = v)
    (r : Fin (L - 1)) :
    (blockNilHeckeHom haL hconst (NilHeckeAlgebra.t Λ r)).val =
      psi Λ Q ⟨a + r.val, by omega⟩ * e Λ Q i := by
  simp [blockNilHeckeHom]

private lemma commute_of_adjoin_generators {R A B : Type*} [CommSemiring R] [Ring A] [Ring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) {s : Set A} (hs : Algebra.adjoin R s = ⊤)
    {y : B} (hcomm : ∀ a ∈ s, Commute (f a) y) (x : A) : Commute (f x) y := by
  have hx : x ∈ Algebra.adjoin R s := by rw [hs]; trivial
  refine Algebra.adjoin_induction (fun a ha ↦ hcomm a ha) (fun r ↦ ?_)
    (fun a b _ _ ha hb ↦ by rw [map_add]; exact ha.add_left hb)
    (fun a b _ _ ha hb ↦ by rw [map_mul]; exact ha.mul_left hb) hx
  rw [AlgHom.commutes]
  exact Algebra.commutes r y

/-- Block nil-Hecke homomorphisms attached to disjoint contiguous blocks commute pointwise in
`WeightCorner Λ Q i`. -/
theorem commute_blockNilHeckeHom {Λ : Type*} [CommRing Λ] {V : Type*} [Fintype V]
    [DecidableEq V] {Q : Matrix V V (MvPolynomial (Fin 2) Λ)}
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {n a₁ L₁ a₂ L₂ : ℕ}
    (h₁ : a₁ + L₁ ≤ n) (h₂ : a₂ + L₂ ≤ n) (hdisj : a₁ + L₁ ≤ a₂ ∨ a₂ + L₂ ≤ a₁)
    {i : Fin n → V} {v₁ v₂ : V}
    (hc₁ : ∀ j : Fin L₁, i ⟨a₁ + j.val, by omega⟩ = v₁)
    (hc₂ : ∀ j : Fin L₂, i ⟨a₂ + j.val, by omega⟩ = v₂)
    (z₁ : NilHeckeAlgebra Λ L₁) (z₂ : NilHeckeAlgebra Λ L₂) :
    Commute (blockNilHeckeHom (Q := Q) h₁ hc₁ z₁) (blockNilHeckeHom (Q := Q) h₂ hc₂ z₂) := by
  refine commute_of_adjoin_generators (blockNilHeckeHom (Q := Q) h₁ hc₁)
    (NilHeckeAlgebra.adjoin_range_x_union_t (R := Λ) (n := L₁)) ?_ z₁
  intro g₁ hg₁
  refine (commute_of_adjoin_generators (blockNilHeckeHom (Q := Q) h₂ hc₂)
    (NilHeckeAlgebra.adjoin_range_x_union_t (R := Λ) (n := L₂)) ?_ z₂).symm
  intro g₂ hg₂
  rcases hg₁ with ⟨j₁, rfl⟩ | ⟨r₁, rfl⟩ <;> rcases hg₂ with ⟨j₂, rfl⟩ | ⟨r₂, rfl⟩
  · apply WeightCorner.ext
    rw [WeightCorner.val_mul, WeightCorner.val_mul, blockNilHeckeHom_x, blockNilHeckeHom_x]
    simp only [neg_mul, mul_neg, neg_neg]
    rw [mul_e_mul_e (y_mul_e Λ Q _ i), mul_e_mul_e (y_mul_e Λ Q _ i), y_mul_y]
  · apply WeightCorner.ext
    rw [WeightCorner.val_mul, WeightCorner.val_mul, blockNilHeckeHom_t, blockNilHeckeHom_x]
    exact block_psi_y_comm_of_ne (Q := Q) h₂ h₁ hc₂ r₂ j₁
      (by have := j₁.isLt; have := r₂.isLt; omega)
      (by have := j₁.isLt; have := r₂.isLt; omega)
  · apply WeightCorner.ext
    rw [WeightCorner.val_mul, WeightCorner.val_mul, blockNilHeckeHom_x, blockNilHeckeHom_t]
    exact (block_psi_y_comm_of_ne (Q := Q) h₁ h₂ hc₁ r₁ j₂
      (by have := j₂.isLt; have := r₁.isLt; omega)
      (by have := j₂.isLt; have := r₁.isLt; omega)).symm
  · apply WeightCorner.ext
    rw [WeightCorner.val_mul, WeightCorner.val_mul, blockNilHeckeHom_t, blockNilHeckeHom_t]
    rw [mul_e_mul_e (block_psi_comm_e h₁ hc₁ r₁), mul_e_mul_e (block_psi_comm_e h₂ hc₂ r₂)]
    have hdist : (a₂ + r₂.val) + 2 ≤ a₁ + r₁.val ∨ (a₁ + r₁.val) + 2 ≤ a₂ + r₂.val := by
      have := r₁.isLt; have := r₂.isLt; omega
    rw [psi_mul_psi_of_distant Λ Q]
    simpa only [Fin.val_mk] using hdist

/-- Negative-variable block polynomial homomorphism `MvPolynomial (Fin L) Λ →ₐ[Λ] MvPolynomial
(Fin n) Λ` sending `X j ↦ -X ⟨a + j, _⟩`. -/
noncomputable def negBlockPolyHom (Λ : Type*) [CommRing Λ] {n : ℕ} (a L : ℕ)
    (haL : a + L ≤ n) : MvPolynomial (Fin L) Λ →ₐ[Λ] MvPolynomial (Fin n) Λ :=
  MvPolynomial.aeval fun j : Fin L ↦
    -(MvPolynomial.X ⟨a + j.val, by omega⟩ : MvPolynomial (Fin n) Λ)

/-- Evaluation of `negBlockPolyHom` on coordinate variables `X j`. -/
@[simp, grind =]
lemma negBlockPolyHom_X {Λ : Type*} [CommRing Λ] {n : ℕ} (a L : ℕ) (haL : a + L ≤ n)
    (j : Fin L) :
    negBlockPolyHom Λ a L haL (MvPolynomial.X j) = -MvPolynomial.X ⟨a + j.val, by omega⟩ := by
  simp [negBlockPolyHom]

private lemma rename_transposition_negBlockPolyHom {Λ : Type*} [CommRing Λ] {n a L : ℕ}
    (haL : a + L ≤ n) (r : Fin (L - 1)) (p : MvPolynomial (Fin L) Λ) :
    MvPolynomial.rename
        (TauCeti.BraidGroup.transposition (⟨a + r.val, by omega⟩ : Fin (n - 1)))
        (negBlockPolyHom Λ a L haL p) =
      negBlockPolyHom Λ a L haL (MvPolynomial.rename (TauCeti.BraidGroup.transposition r) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.rename_X, negBlockPolyHom_X, map_neg, hp]
    congr 1; congr 1; congr 1
    let r' : Fin (n - 1) := ⟨a + r.val, by omega⟩
    apply Fin.ext
    rw [TauCeti.BraidGroup.transposition_eq_swap, TauCeti.BraidGroup.transposition_eq_swap]
    by_cases hj1 : j = TauCeti.BraidGroup.strand r
    · subst hj1
      have h1 : (⟨a + (TauCeti.BraidGroup.strand r).val, by omega⟩ : Fin n) =
          TauCeti.BraidGroup.strand r' := (block_strand_val haL r).symm
      rw [h1, Equiv.swap_apply_left, Equiv.swap_apply_left]
      simp [TauCeti.BraidGroup.val_strandSucc]; omega
    · by_cases hj2 : j = TauCeti.BraidGroup.strandSucc r
      · subst hj2
        have h2 : (⟨a + (TauCeti.BraidGroup.strandSucc r).val, by omega⟩ : Fin n) =
            TauCeti.BraidGroup.strandSucc r' := (block_strandSucc_val haL r).symm
        rw [h2, Equiv.swap_apply_right, Equiv.swap_apply_right]
        simp [TauCeti.BraidGroup.val_strand]
      · have hne1 : (⟨a + j.val, by omega⟩ : Fin n) ≠ TauCeti.BraidGroup.strand r' := by
          intro h; apply hj1
          rw [block_strand_val haL r] at h
          exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
        have hne2 : (⟨a + j.val, by omega⟩ : Fin n) ≠ TauCeti.BraidGroup.strandSucc r' := by
          intro h; apply hj2
          rw [block_strandSucc_val haL r] at h
          exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Equiv.swap_apply_of_ne_of_ne hj1 hj2]

/-- Transpositions supported in one block fix `negBlockPolyHom` images of any disjoint block. -/
theorem rename_transposition_negBlockPolyHom_of_disjoint {Λ : Type*} [CommRing Λ]
    {n a₁ L₁ a₂ L₂ : ℕ} (h₁ : a₁ + L₁ ≤ n) (h₂ : a₂ + L₂ ≤ n)
    (hdisj : a₁ + L₁ ≤ a₂ ∨ a₂ + L₂ ≤ a₁) (r : Fin (L₁ - 1)) (p : MvPolynomial (Fin L₂) Λ) :
    MvPolynomial.rename
        (TauCeti.BraidGroup.transposition (⟨a₁ + r.val, by omega⟩ : Fin (n - 1)))
        (negBlockPolyHom Λ a₂ L₂ h₂ p) = negBlockPolyHom Λ a₂ L₂ h₂ p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, negBlockPolyHom_X, map_neg, MvPolynomial.rename_X, hp]
    let r' : Fin (n - 1) := ⟨a₁ + r.val, by omega⟩
    let j' : Fin n := ⟨a₂ + j.val, by omega⟩
    have hne₁ : j' ≠ TauCeti.BraidGroup.strand r' := by
      intro h; have hval := congrArg Fin.val h
      simp [j', r', TauCeti.BraidGroup.val_strand] at hval; omega
    have hne₂ : j' ≠ TauCeti.BraidGroup.strandSucc r' := by
      intro h; have hval := congrArg Fin.val h
      simp [j', r', TauCeti.BraidGroup.val_strandSucc] at hval; omega
    have hfix : TauCeti.BraidGroup.transposition r' j' = j' := by
      rw [TauCeti.BraidGroup.transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne hne₁ hne₂
    rw [hfix]

private lemma neg_adjDividedDiff_negBlockPolyHom {Λ : Type*} [CommRing Λ] {n a L : ℕ}
    (haL : a + L ≤ n) (r : Fin (L - 1)) (p : MvPolynomial (Fin L) Λ) :
    -PaperLib.MvPolynomial.adjDividedDiff Λ (⟨a + r.val, by omega⟩ : Fin (n - 1))
        (negBlockPolyHom Λ a L haL p) =
      negBlockPolyHom Λ a L haL (PaperLib.MvPolynomial.adjDividedDiff Λ r p) := by
  let r' : Fin (n - 1) := ⟨a + r.val, by omega⟩
  have h1 : PaperLib.MvPolynomial.adjDividedDiff Λ r' (negBlockPolyHom Λ a L haL p) =
      -negBlockPolyHom Λ a L haL (PaperLib.MvPolynomial.adjDividedDiff Λ r p) := by
    rw [PaperLib.MvPolynomial.adjDividedDiff_eq_iff, rename_transposition_negBlockPolyHom]
    have hX : (MvPolynomial.X (TauCeti.BraidGroup.strand r') -
          MvPolynomial.X (TauCeti.BraidGroup.strandSucc r') : MvPolynomial (Fin n) Λ) =
        -negBlockPolyHom Λ a L haL
          (MvPolynomial.X (TauCeti.BraidGroup.strand r) -
            MvPolynomial.X (TauCeti.BraidGroup.strandSucc r)) := by
      rw [map_sub, negBlockPolyHom_X, negBlockPolyHom_X,
        ← block_strand_val haL r, ← block_strandSucc_val haL r]
      ring
    rw [hX, neg_mul_neg, ← map_mul, PaperLib.MvPolynomial.mul_adjDividedDiff, map_sub]
  rw [h1, neg_neg]

private lemma polyRep_blockNilHeckeHom_x_single {Λ : Type*} [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] {Q : Matrix V V (MvPolynomial (Fin 2) Λ)}
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {n a L : ℕ} (haL : a + L ≤ n)
    {i : Fin n → V} {v : V} (hconst : ∀ j : Fin L, i ⟨a + j.val, by omega⟩ = v)
    (g : MvPolynomial (Fin n) Λ) (j : Fin L) (q : MvPolynomial (Fin L) Λ) :
    polyRep Λ Q n (blockNilHeckeHom (Q := Q) haL hconst (NilHeckeAlgebra.x Λ j)).val
        (Pi.single i (g * negBlockPolyHom Λ a L haL q)) =
      Pi.single i (g * negBlockPolyHom Λ a L haL
        (NilHeckeAlgebra.polyRep Λ L (NilHeckeAlgebra.x Λ j) q)) := by
  rw [blockNilHeckeHom_x, map_mul, map_neg, mul_apply_eq_comp,
    polyRep_e, polyEndE_apply_eq_single, Pi.single_eq_same,
    LinearMap.neg_apply, polyRep_y, polyEndY_single, NilHeckeAlgebra.polyRep_x]
  have hlmul : Algebra.lmul Λ (MvPolynomial (Fin L) Λ) (MvPolynomial.X j) q =
      MvPolynomial.X j * q := rfl
  rw [hlmul, ← Pi.single_neg, map_mul, negBlockPolyHom_X]
  congr 1; ring

private lemma polyRep_blockNilHeckeHom_t_single {Λ : Type*} [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] {Q : Matrix V V (MvPolynomial (Fin 2) Λ)}
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {n a L : ℕ} (haL : a + L ≤ n)
    {i : Fin n → V} {v : V} (hconst : ∀ j : Fin L, i ⟨a + j.val, by omega⟩ = v)
    {g : MvPolynomial (Fin n) Λ}
    (hg : ∀ r : Fin (L - 1),
      MvPolynomial.rename (TauCeti.BraidGroup.transposition (⟨a + r.val, by omega⟩ : Fin (n - 1)))
        g = g)
    (r : Fin (L - 1)) (q : MvPolynomial (Fin L) Λ) :
    polyRep Λ Q n (blockNilHeckeHom (Q := Q) haL hconst (NilHeckeAlgebra.t Λ r)).val
        (Pi.single i (g * negBlockPolyHom Λ a L haL q)) =
      Pi.single i (g * negBlockPolyHom Λ a L haL
        (NilHeckeAlgebra.polyRep Λ L (NilHeckeAlgebra.t Λ r) q)) := by
  rw [blockNilHeckeHom_t, map_mul, mul_apply_eq_comp, polyRep_e, polyEndE_apply_eq_single,
    Pi.single_eq_same, polyRep_psi]
  let r' : Fin (n - 1) := ⟨a + r.val, by omega⟩
  have h0 : i (TauCeti.BraidGroup.strand r') = v := block_i_strand haL hconst r
  have h1 : i (TauCeti.BraidGroup.strandSucc r') = v := block_i_strandSucc haL hconst r
  rw [polyEndPsi_single_of_eq Λ Q r' (h0.trans h1.symm), NilHeckeAlgebra.polyRep_t]
  have hrg : MvPolynomial.rename (Equiv.swap (TauCeti.BraidGroup.strand r')
      (TauCeti.BraidGroup.strandSucc r')) g = g := by
    simpa [r', TauCeti.BraidGroup.transposition_eq_swap] using hg r
  rw [PaperLib.MvPolynomial.adjDividedDiff_apply,
    PaperLib.MvPolynomial.swapDividedDiff_mul_of_rename_swap_eq _ hrg,
    ← mul_neg, ← PaperLib.MvPolynomial.adjDividedDiff_apply,
    neg_adjDividedDiff_negBlockPolyHom haL r q]

/-- Intertwining of `blockNilHeckeHom` under Rouquier's polynomial representation with the
nil-Hecke polynomial representation on `negBlockPolyHom Λ a L haL` against any block-invariant
polynomial factor `g`. -/
theorem polyRep_blockNilHeckeHom_single {Λ : Type*} [CommRing Λ] {V : Type*} [Fintype V]
    [LinearOrder V] {Q : Matrix V V (MvPolynomial (Fin 2) Λ)}
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {n a L : ℕ} (haL : a + L ≤ n)
    {i : Fin n → V} {v : V} (hconst : ∀ j : Fin L, i ⟨a + j.val, by omega⟩ = v)
    {g : MvPolynomial (Fin n) Λ}
    (hg : ∀ r : Fin (L - 1),
      MvPolynomial.rename (TauCeti.BraidGroup.transposition (⟨a + r.val, by omega⟩ : Fin (n - 1)))
        g = g)
    (z : NilHeckeAlgebra Λ L) (p : MvPolynomial (Fin L) Λ) :
    polyRep Λ Q n (blockNilHeckeHom (Q := Q) haL hconst z).val
        (Pi.single i (g * negBlockPolyHom Λ a L haL p)) =
      Pi.single i (g * negBlockPolyHom Λ a L haL (NilHeckeAlgebra.polyRep Λ L z p)) := by
  have hz : z ∈ Algebra.adjoin Λ
      (Set.range (NilHeckeAlgebra.x Λ : Fin L → NilHeckeAlgebra Λ L) ∪
        Set.range (NilHeckeAlgebra.t Λ : Fin (L - 1) → NilHeckeAlgebra Λ L)) := by
    rw [NilHeckeAlgebra.adjoin_range_x_union_t]; trivial
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hz p
  · rintro _ (⟨j, rfl⟩ | ⟨r, rfl⟩) q
    · exact polyRep_blockNilHeckeHom_x_single haL hconst g j q
    · exact polyRep_blockNilHeckeHom_t_single haL hconst hg r q
  · intro c q
    rw [(blockNilHeckeHom (Q := Q) haL hconst).commutes c, WeightCorner.val_algebraMap, map_mul,
      mul_apply_eq_comp, polyRep_e, polyEndE_apply_eq_single, Pi.single_eq_same,
      (polyRep Λ Q n).commutes c, (NilHeckeAlgebra.polyRep Λ L).commutes c,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul, mul_smul_comm,
      Pi.single_smul]
  · intro x y _ _ hx hy q
    rw [map_add, WeightCorner.val_add, map_add, LinearMap.add_apply, hx q, hy q,
      map_add, LinearMap.add_apply, map_add, mul_add, Pi.single_add]
  · intro x y _ _ hx hy q
    rw [map_mul, WeightCorner.val_mul, map_mul, mul_apply_eq_comp, hy q,
      hx (NilHeckeAlgebra.polyRep Λ L y q), map_mul, mul_apply_eq_comp]

private lemma e_mul_y {Λ : Type*} [CommRing Λ] {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V (MvPolynomial (Fin 2) Λ)} {n : ℕ} (k : Fin n) (i : Fin n → V) :
    e Λ Q i * y Λ Q k = y Λ Q k * e Λ Q i := (y_mul_e Λ Q k i).symm

private lemma e_mul_dotAlgHom {Λ : Type*} [CommRing Λ] {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V (MvPolynomial (Fin 2) Λ)} {n : ℕ} (f : MvPolynomial (Fin n) Λ)
    (i : Fin n → V) :
    e Λ Q i * dotAlgHom Λ Q n f = dotAlgHom Λ Q n f * e Λ Q i :=
  (commute_dotAlgHom_e Λ Q f i).symm

private lemma psi_mul_y_of_eq {Λ : Type*} [CommRing Λ] {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V (MvPolynomial (Fin 2) Λ)} {n : ℕ} (r : Fin (n - 1)) {i : Fin n → V}
    (hi : i (TauCeti.BraidGroup.strand r) = i (TauCeti.BraidGroup.strandSucc r)) (k : Fin n) :
    psi Λ Q r * y Λ Q k * e Λ Q i =
      (y Λ Q (TauCeti.BraidGroup.transposition r k) * psi Λ Q r -
        dotAlgHom Λ Q n (PaperLib.MvPolynomial.adjDividedDiff Λ r (MvPolynomial.X k))) *
        e Λ Q i := by
  have hrel := psi_y_sub_mul_e Λ Q r k i
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), sub_mul] at hrel
  by_cases hk1 : k = TauCeti.BraidGroup.strand r
  · subst hk1
    simp only [↓reduceIte] at hrel
    rw [PaperLib.MvPolynomial.adjDividedDiff_apply,
      PaperLib.MvPolynomial.swapDividedDiff_X_left, map_one, sub_mul, one_mul]
    rw [sub_eq_iff_eq_add] at hrel
    rw [hrel]; abel
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk1)] at hrel
    by_cases hk2 : k = TauCeti.BraidGroup.strandSucc r
    · subst hk2
      simp only [↓reduceIte] at hrel
      rw [PaperLib.MvPolynomial.adjDividedDiff_apply,
        PaperLib.MvPolynomial.swapDividedDiff_X_right, map_neg, map_one, sub_neg_eq_add,
        add_mul, one_mul]
      rw [sub_eq_iff_eq_add] at hrel
      rw [hrel, add_comm]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk2)] at hrel
      rw [PaperLib.MvPolynomial.adjDividedDiff_apply,
        PaperLib.MvPolynomial.swapDividedDiff_X_of_ne _ hk1 hk2, map_zero, sub_zero]
      exact sub_eq_zero.mp hrel

/-- Same-residue twisted Leibniz rule in `QuiverHeckeAlgebra`:
`ψ_r dotAlgHom(f) e(i) = (dotAlgHom(s_r f) ψ_r - dotAlgHom(∂_r f)) e(i)` when
`i (strand r) = i (strandSucc r)`. -/
theorem psi_mul_dotAlgHom_of_eq {Λ : Type*} [CommRing Λ] {V : Type*} [Fintype V] [DecidableEq V]
    {Q : Matrix V V (MvPolynomial (Fin 2) Λ)} {n : ℕ} (r : Fin (n - 1)) {i : Fin n → V}
    (hi : i (TauCeti.BraidGroup.strand r) = i (TauCeti.BraidGroup.strandSucc r))
    (f : MvPolynomial (Fin n) Λ) :
    psi Λ Q r * dotAlgHom Λ Q n f * e Λ Q i =
      (dotAlgHom Λ Q n (MvPolynomial.rename (TauCeti.BraidGroup.transposition r) f) * psi Λ Q r -
        dotAlgHom Λ Q n (PaperLib.MvPolynomial.adjDividedDiff Λ r f)) * e Λ Q i := by
  have hpsi_e : e Λ Q i * psi Λ Q r = psi Λ Q r * e Λ Q i := by
    have hfix : QuiverHecke.permAct (TauCeti.BraidGroup.transposition r) i = i := by
      rw [TauCeti.BraidGroup.transposition_eq_swap]
      exact QuiverHecke.permAct_swap_eq_self hi
    simpa [hfix] using (psi_mul_e Λ Q r i).symm
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.rename_C, PaperLib.MvPolynomial.adjDividedDiff_apply,
      PaperLib.MvPolynomial.swapDividedDiff_C, map_zero, sub_zero, dotAlgHom_C,
      ← Algebra.commutes]
  | add p q hp hq =>
    simp only [map_add, mul_add, add_mul, hp, hq, sub_mul]
    abel
  | mul_X p k hp =>
    have hleib : PaperLib.MvPolynomial.adjDividedDiff Λ r (p * MvPolynomial.X k) =
        PaperLib.MvPolynomial.adjDividedDiff Λ r p * MvPolynomial.X k +
          MvPolynomial.rename (TauCeti.BraidGroup.transposition r) p *
            PaperLib.MvPolynomial.adjDividedDiff Λ r (MvPolynomial.X k) := by
      rw [PaperLib.MvPolynomial.adjDividedDiff_apply, PaperLib.MvPolynomial.swapDividedDiff_mul,
        ← TauCeti.BraidGroup.transposition_eq_swap]
      rfl
    have h1 : psi Λ Q r * dotAlgHom Λ Q n (p * MvPolynomial.X k) * e Λ Q i =
        (psi Λ Q r * dotAlgHom Λ Q n p * e Λ Q i) * y Λ Q k := by
      rw [map_mul, dotAlgHom_X, mul_assoc, mul_assoc, y_mul_e, ← mul_assoc, ← mul_assoc]
    rw [h1, hp]
    simp only [sub_mul]
    have ht1 : dotAlgHom Λ Q n (MvPolynomial.rename (TauCeti.BraidGroup.transposition r) p) *
        psi Λ Q r * e Λ Q i * y Λ Q k =
        dotAlgHom Λ Q n (MvPolynomial.rename (TauCeti.BraidGroup.transposition r) p) *
          (psi Λ Q r * y Λ Q k * e Λ Q i) := by
      rw [mul_assoc, mul_assoc (dotAlgHom Λ Q n _), mul_assoc (psi Λ Q r), e_mul_y,
        ← mul_assoc (psi Λ Q r), ← mul_assoc]
    have ht2 : dotAlgHom Λ Q n (PaperLib.MvPolynomial.adjDividedDiff Λ r p) * e Λ Q i * y Λ Q k =
        dotAlgHom Λ Q n (PaperLib.MvPolynomial.adjDividedDiff Λ r p) * y Λ Q k * e Λ Q i := by
      rw [mul_assoc, e_mul_y, ← mul_assoc]
    rw [ht1, ht2, psi_mul_y_of_eq r hi k, map_mul, MvPolynomial.rename_X, map_mul, hleib,
      map_add, map_mul, map_mul, dotAlgHom_X, dotAlgHom_X]
    simp only [sub_mul, mul_sub, add_mul, mul_assoc]
    abel

/-- If `f` is invariant under all adjacent transpositions inside `[a, a + L)`, then
`dotAlgHom Λ Q n f * e Λ Q i` commutes with the entire image of `blockNilHeckeHom`. -/
theorem commute_blockNilHeckeHom_dotAlgHom {Λ : Type*} [CommRing Λ] {V : Type*} [Fintype V]
    [DecidableEq V] {Q : Matrix V V (MvPolynomial (Fin 2) Λ)}
    [NilHecke.IsParameterMatrix (QuiverHecke.varSwap Λ).toRingHom Q] {n a L : ℕ} (haL : a + L ≤ n)
    {i : Fin n → V} {v : V} (hconst : ∀ j : Fin L, i ⟨a + j.val, by omega⟩ = v)
    {f : MvPolynomial (Fin n) Λ}
    (hf : ∀ r : Fin (L - 1),
      MvPolynomial.rename (TauCeti.BraidGroup.transposition (⟨a + r.val, by omega⟩ : Fin (n - 1)))
        f = f)
    (z : NilHeckeAlgebra Λ L) :
    Commute (blockNilHeckeHom (Q := Q) haL hconst z).val (dotAlgHom Λ Q n f * e Λ Q i) := by
  let fC : WeightCorner Λ Q i :=
    ⟨dotAlgHom Λ Q n f * e Λ Q i,
      by rw [← mul_assoc, e_mul_dotAlgHom, mul_assoc, e_mul_self],
      by rw [mul_assoc, e_mul_self]⟩
  suffices hC : Commute (blockNilHeckeHom (Q := Q) haL hconst z) fC
    from congrArg WeightCorner.val hC
  refine commute_of_adjoin_generators (blockNilHeckeHom (Q := Q) haL hconst)
    (NilHeckeAlgebra.adjoin_range_x_union_t (R := Λ) (n := L)) ?_ z
  rintro _ (⟨j, rfl⟩ | ⟨r, rfl⟩)
  · apply WeightCorner.ext
    rw [WeightCorner.val_mul, WeightCorner.val_mul, blockNilHeckeHom_x]
    change (-y Λ Q _ * e Λ Q i) * (dotAlgHom Λ Q n f * e Λ Q i) =
      (dotAlgHom Λ Q n f * e Λ Q i) * (-y Λ Q _ * e Λ Q i)
    simp only [neg_mul, mul_neg]
    congr 1
    have hcomm_yf : y Λ Q ⟨a + j.val, by omega⟩ * dotAlgHom Λ Q n f =
        dotAlgHom Λ Q n f * y Λ Q ⟨a + j.val, by omega⟩ := by
      rw [← dotAlgHom_X, ← map_mul, ← map_mul, mul_comm]
    rw [mul_e_mul_e (commute_dotAlgHom_e Λ Q f i).eq,
      mul_e_mul_e (y_mul_e Λ Q _ i), hcomm_yf]
  · apply WeightCorner.ext
    rw [WeightCorner.val_mul, WeightCorner.val_mul, blockNilHeckeHom_t]
    let r' : Fin (n - 1) := ⟨a + r.val, by omega⟩
    have hi : i (TauCeti.BraidGroup.strand r') = i (TauCeti.BraidGroup.strandSucc r') :=
      (block_i_strand haL hconst r).trans (block_i_strandSucc haL hconst r).symm
    have hdd0 : PaperLib.MvPolynomial.adjDividedDiff Λ r' f = 0 := by
      rw [PaperLib.MvPolynomial.adjDividedDiff_apply,
        PaperLib.MvPolynomial.swapDividedDiff_eq_zero_iff,
        ← TauCeti.BraidGroup.transposition_eq_swap]
      exact hf r
    have hcomm_pf := psi_mul_dotAlgHom_of_eq (Λ := Λ) (Q := Q) r' hi f
    rw [hf r, hdd0, map_zero, sub_zero] at hcomm_pf
    change (psi Λ Q r' * e Λ Q i) * (dotAlgHom Λ Q n f * e Λ Q i) =
      (dotAlgHom Λ Q n f * e Λ Q i) * (psi Λ Q r' * e Λ Q i)
    rw [mul_e_mul_e (commute_dotAlgHom_e Λ Q f i).eq,
      mul_e_mul_e (block_psi_comm_e haL hconst r), hcomm_pf]

end BlockEmbedding

end QuiverHeckeAlgebra

end PaperLib
