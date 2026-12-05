/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import PaperLib.Algebra.QuantumGroup.QuantumToroidalGl1

import TauCeti.Algebra.RingQuot
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

/-!
# Internal $\mathbb{Z}^2$-Grading on $U_{q_1, q_2, q_3}(\ddot{\mathfrak{gl}}_1)$

This module equips both `FreeAlgebra R QuantumToroidalGl1.Gen` (`freeGrade R`) and the quotient
algebra `QuantumToroidalGl1.ToroidalAlgebra R q₁ q₂ q₃ gTilde` (`grade R q₁ q₂ q₃ gTilde`) with
their canonical internal $\mathbb{Z}^2$-grading via the homogeneity of every defining relator
(`isHomogeneous_rel_sub`). All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `QuantumToroidalGl1.genDeg`: canonical $\mathbb{Z}^2$-degree assignment on
  `QuantumToroidalGl1.Gen`.
- `QuantumToroidalGl1.freeGrade`: degree-$d$ homogeneous $R$-submodule of `FreeAlgebra R Gen`.
- `QuantumToroidalGl1.grade`: degree-$d$ homogeneous $R$-submodule of
  `ToroidalAlgebra R q₁ q₂ q₃ gTilde`.

## Main results

- `QuantumToroidalGl1.isInternal_freeGrade`, `QuantumToroidalGl1.instGradedAlgebraFreeGrade`:
  internal $\mathbb{Z}^2$-grading on `FreeAlgebra R Gen`.
- `QuantumToroidalGl1.isHomogeneous_rel_sub`: homogeneity of every defining relator `a - b`.
- `QuantumToroidalGl1.isInternal_grade`, `QuantumToroidalGl1.instGradedAlgebraGrade`: internal
  $\mathbb{Z}^2$-grading on `ToroidalAlgebra R q₁ q₂ q₃ gTilde`.
- `QuantumToroidalGl1.eGen_mem_grade`, `QuantumToroidalGl1.fGen_mem_grade`,
  `QuantumToroidalGl1.kPosGen_mem_grade`, `QuantumToroidalGl1.kNegGen_mem_grade`,
  `QuantumToroidalGl1.cGen_mem_grade`, `QuantumToroidalGl1.cInvGen_mem_grade`,
  `QuantumToroidalGl1.cZPow_mem_grade`: homogeneous degrees of the Drinfeld generators and central
  powers.

## References

- J. Ding and K. Iohara, *Generalization of Drinfeld Quantum Affine Algebras*, Letters in
  Mathematical Physics **41** (1997), no. 2, 181–193, doi:10.1023/a:1007341410987.
- B. Feigin, M. Jimbo, T. Miwa, and E. Mukhin, *Quantum toroidal $\mathfrak{gl}_1$-algebra: Plane
  partitions*, Kyoto Journal of Mathematics **52** (2012), no. 3, 621–659,
  doi:10.1215/21562261-1625217.
- C. Kassel, *Quantum Groups*, Graduate Texts in Mathematics 155, Springer-Verlag, New York, 1995,
  doi:10.1007/978-1-4612-0783-2.
-/

public section

namespace QuantumToroidalGl1

universe u

section Grading

open scoped DirectSum

/-- Canonical $\mathbb{Z}^2$-degree on generators: $\deg(\mathsf{E}_m) = (1, m)$,
$\deg(\mathsf{F}_n) = (-1, n)$, $\deg(\mathsf{K}^+_r) = (0, r)$,
$\deg(\mathsf{K}^-_r) = (0, -r)$, and $\deg(C^{\pm 1}) = (0, 0)$. -/
def genDeg : Gen → ℤ × ℤ
  | .E m => (1, m)
  | .F n => (-1, n)
  | .KPos r => (0, (r : ℤ))
  | .KNeg r => (0, -(r : ℤ))
  | .C => (0, 0)
  | .CInv => (0, 0)

@[simp] lemma genDeg_e (m : ℤ) : genDeg (.E m) = (1, m) := by rfl

@[simp] lemma genDeg_f (n : ℤ) : genDeg (.F n) = (-1, n) := by rfl

@[simp] lemma genDeg_kPos (r : ℕ) : genDeg (.KPos r) = (0, (r : ℤ)) := by rfl

@[simp] lemma genDeg_kNeg (r : ℕ) : genDeg (.KNeg r) = (0, -(r : ℤ)) := by rfl

@[simp] lemma genDeg_c : genDeg .C = (0, 0) := by rfl

@[simp] lemma genDeg_cInv : genDeg .CInv = (0, 0) := by rfl

/-- Homogeneous degree-`d` piece of `FreeAlgebra R Gen`. -/
def freeGrade (R : Type u) [CommRing R] (d : ℤ × ℤ) : Submodule R (FreeAlgebra R Gen) :=
  Submodule.span R {a | ∃ w : List Gen, (w.map genDeg).sum = d ∧
    (w.map (FreeAlgebra.ι R)).prod = a}

/-- Unfolding equality for `freeGrade`. -/
lemma freeGrade_def (R : Type u) [CommRing R] (d : ℤ × ℤ) :
    freeGrade R d = Submodule.span R {a | ∃ w : List Gen, (w.map genDeg).sum = d ∧
      (w.map (FreeAlgebra.ι R)).prod = a} := by rfl

private lemma prod_mem_freeGrade {R : Type u} [CommRing R] (w : List Gen) :
    (w.map (FreeAlgebra.ι R)).prod ∈ freeGrade R (w.map genDeg).sum :=
  Submodule.subset_span ⟨w, rfl, rfl⟩

private lemma ι_mem_freeGrade {R : Type u} [CommRing R] (g : Gen) :
    FreeAlgebra.ι R g ∈ freeGrade R (genDeg g) := by
  simpa using prod_mem_freeGrade (R := R) [g]

instance instGradedMonoidFreeGrade (R : Type u) [CommRing R] :
    SetLike.GradedMonoid (freeGrade R) where
  one_mem := Submodule.subset_span ⟨[], by simp, by simp⟩
  mul_mem d₁ d₂ a₁ a₂ ha₁ ha₂ := by
    have hmul : freeGrade R d₁ * freeGrade R d₂ ≤ freeGrade R (d₁ + d₂) := by
      rw [freeGrade_def, freeGrade_def, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨w₁, rfl, rfl⟩, _, ⟨w₂, rfl, rfl⟩, rfl⟩
      simpa [List.map_append, List.sum_append, List.prod_append] using
        prod_mem_freeGrade (R := R) (w₁ ++ w₂)
    exact hmul (Submodule.mul_mem_mul ha₁ ha₂)

private noncomputable def freeDecompose (R : Type u) [CommRing R] :
    FreeAlgebra R Gen →ₐ[R] ⨁ d : ℤ × ℤ, freeGrade R d :=
  FreeAlgebra.lift R fun g ↦ DirectSum.of (fun d : ℤ × ℤ ↦ ↥(freeGrade R d)) (genDeg g)
    ⟨FreeAlgebra.ι R g, ι_mem_freeGrade g⟩

private lemma freeDecompose_ι {R : Type u} [CommRing R] (g : Gen) :
    freeDecompose R (FreeAlgebra.ι R g) =
      DirectSum.of (fun d : ℤ × ℤ ↦ ↥(freeGrade R d)) (genDeg g)
        ⟨FreeAlgebra.ι R g, ι_mem_freeGrade g⟩ :=
  FreeAlgebra.lift_ι_apply _ g

private lemma freeDecompose_prod {R : Type u} [CommRing R] (w : List Gen) :
    freeDecompose R (w.map (FreeAlgebra.ι R)).prod =
      DirectSum.of (fun d : ℤ × ℤ ↦ ↥(freeGrade R d)) (w.map genDeg).sum
        ⟨(w.map (FreeAlgebra.ι R)).prod, prod_mem_freeGrade w⟩ := by
  induction w with
  | nil => simp only [List.map_nil, List.prod_nil, map_one, DirectSum.one_def]; rfl
  | cons g w ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, freeDecompose_ι, ih, DirectSum.of_mul_of]
    rfl

private lemma freeDecompose_apply {R : Type u} [CommRing R] (d : ℤ × ℤ) (a : freeGrade R d) :
    freeDecompose R (a : FreeAlgebra R Gen) =
      DirectSum.of (fun d : ℤ × ℤ ↦ ↥(freeGrade R d)) d a := by
  obtain ⟨a, ha⟩ := a
  induction ha using Submodule.span_induction with
  | mem a ha => obtain ⟨w, rfl, rfl⟩ := ha; exact freeDecompose_prod w
  | zero => rw [map_zero]; exact (map_zero _).symm
  | add _ _ _ _ ihu ihv => rw [map_add, ihu, ihv, ← map_add]; rfl
  | smul _ _ _ ihu => rw [map_smul, ihu, ← DirectSum.of_smul]; rfl

/-- Internal $\mathbb{Z}^2$-grading on `FreeAlgebra R Gen`. -/
theorem isInternal_freeGrade (R : Type u) [CommRing R] : DirectSum.IsInternal (freeGrade R) := by
  let _ : GradedAlgebra (freeGrade R) :=
    GradedAlgebra.ofAlgHom (freeGrade R) (freeDecompose R)
      (FreeAlgebra.hom_ext <| funext fun g ↦ by
        simp only [Function.comp_apply, AlgHom.comp_apply, AlgHom.id_apply, freeDecompose_ι,
          DirectSum.coeAlgHom_of])
      fun d a ↦ freeDecompose_apply d a
  exact DirectSum.Decomposition.isInternal (freeGrade R)

noncomputable instance instGradedAlgebraFreeGrade (R : Type u) [CommRing R] :
    GradedAlgebra (freeGrade R) :=
  (isInternal_freeGrade R).gradedAlgebra

private lemma mul_mem_freeGrade {R : Type u} [CommRing R] {d₁ d₂ d : ℤ × ℤ}
    {a b : FreeAlgebra R Gen} (ha : a ∈ freeGrade R d₁) (hb : b ∈ freeGrade R d₂)
    (hd : d₁ + d₂ = d) : a * b ∈ freeGrade R d := by
  subst hd; exact SetLike.mul_mem_graded ha hb

private lemma lie_mem_freeGrade {R : Type u} [CommRing R] {d₁ d₂ d : ℤ × ℤ}
    {a b : FreeAlgebra R Gen} (ha : a ∈ freeGrade R d₁) (hb : b ∈ freeGrade R d₂)
    (hd : d₁ + d₂ = d) : ⁅a, b⁆ ∈ freeGrade R d := by
  rw [Ring.lie_def]
  exact Submodule.sub_mem _ (mul_mem_freeGrade ha hb hd)
    (mul_mem_freeGrade hb ha ((add_comm d₂ d₁).trans hd))

private lemma zPowPair_mem_freeGrade (R : Type u) [CommRing R] (k : ℤ) :
    zPowPair (FreeAlgebra.ι R .C) (FreeAlgebra.ι R .CInv) k ∈ freeGrade R (0, 0) := by
  rw [zPowPair_def]; split_ifs
  · simpa [genDeg_c] using SetLike.pow_mem_graded k.natAbs (ι_mem_freeGrade (R := R) .C)
  · simpa [genDeg_cInv] using SetLike.pow_mem_graded (-k).natAbs (ι_mem_freeGrade (R := R) .CInv)

private lemma modeExt_kPos_mem_freeGrade (R : Type u) [CommRing R] (m : ℤ) :
    modeExt (FreeAlgebra.ι R ∘ Gen.KPos) m ∈ freeGrade R (0, m) := by
  rw [modeExt_def]; split_ifs with hm
  · have h := ι_mem_freeGrade (R := R) (.KPos m.natAbs)
    rwa [genDeg_kPos, Int.natAbs_of_nonneg hm] at h
  · exact zero_mem _

private lemma modeExt_kNeg_mem_freeGrade (R : Type u) [CommRing R] (m : ℤ) :
    modeExt (FreeAlgebra.ι R ∘ Gen.KNeg) m ∈ freeGrade R (0, -m) := by
  rw [modeExt_def]; split_ifs with hm
  · have h := ι_mem_freeGrade (R := R) (.KNeg m.natAbs)
    rwa [genDeg_kNeg, Int.natAbs_of_nonneg hm] at h
  · exact zero_mem _

private lemma serreSum_mem_freeGrade {R : Type u} [CommRing R] {x : ℤ → FreeAlgebra R Gen}
    {d₁ : ℤ} (hx : ∀ m, x m ∈ freeGrade R (d₁, m)) (m₁ m₂ m₃ : ℤ) :
    serreSum x m₁ m₂ m₃ ∈ freeGrade R (3 * d₁, m₁ + m₂ + m₃) := by
  have term (a b c : ℤ) (hsum : a + b + c = m₁ + m₂ + m₃) :
      ⁅x a, ⁅x (b + 1), x (c - 1)⁆⁆ ∈ freeGrade R (3 * d₁, m₁ + m₂ + m₃) :=
    lie_mem_freeGrade (hx a) (lie_mem_freeGrade (hx (b + 1)) (hx (c - 1)) rfl)
      (Prod.ext (by dsimp; ring) (by dsimp; linarith))
  rw [serreSum_def]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.add_mem _ (term m₁ m₂ m₃ rfl) (term m₁ m₃ m₂ (by ring)))
    (term m₂ m₁ m₃ (by ring))) (term m₂ m₃ m₁ (by ring)))
    (term m₃ m₁ m₂ (by ring))) (term m₃ m₂ m₁ (by ring))

private lemma isHomogeneous_mul_sub_one {R : Type u} [CommRing R] {g₁ g₂ : Gen}
    (hd : genDeg g₁ + genDeg g₂ = (0, 0)) :
    SetLike.IsHomogeneousElem (freeGrade R) (FreeAlgebra.ι R g₁ * FreeAlgebra.ι R g₂ - 1) :=
  ⟨(0, 0), Submodule.sub_mem _
    (mul_mem_freeGrade (ι_mem_freeGrade g₁) (ι_mem_freeGrade g₂) hd)
    SetLike.GradedOne.one_mem⟩

private lemma isHomogeneous_comm_sub {R : Type u} [CommRing R] {g₁ g₂ : Gen} :
    SetLike.IsHomogeneousElem (freeGrade R)
      (FreeAlgebra.ι R g₁ * FreeAlgebra.ι R g₂ - FreeAlgebra.ι R g₂ * FreeAlgebra.ι R g₁) :=
  ⟨genDeg g₁ + genDeg g₂, Submodule.sub_mem _
    (mul_mem_freeGrade (ι_mem_freeGrade g₁) (ι_mem_freeGrade g₂) rfl)
    (mul_mem_freeGrade (ι_mem_freeGrade g₂) (ι_mem_freeGrade g₁) (add_comm _ _))⟩

private lemma isHomogeneous_sum_sub_swap {R : Type u} [CommRing R] {ι : Type*} [Fintype ι]
    {c₁ c₂ : ι → R} {u v : ι → FreeAlgebra R Gen} {du dv : ι → ℤ × ℤ} {d : ℤ × ℤ}
    (hu : ∀ i, u i ∈ freeGrade R (du i)) (hv : ∀ i, v i ∈ freeGrade R (dv i))
    (hd : ∀ i, du i + dv i = d) :
    SetLike.IsHomogeneousElem (freeGrade R)
      ((∑ i, c₁ i • (u i * v i)) - ∑ i, c₂ i • (v i * u i)) :=
  ⟨d, Submodule.sub_mem _
    (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (mul_mem_freeGrade (hu i) (hv i) (hd i)))
    (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (mul_mem_freeGrade (hv i) (hu i) ((add_comm (dv i) (du i)).trans
        (hd i))))⟩

private lemma isHomogeneous_sum_sub_swap_left {R : Type u} [CommRing R] {ι : Type*} [Fintype ι]
    {c₁ c₂ : ι → R} {z u v : ι → FreeAlgebra R Gen} {du dv : ι → ℤ × ℤ} {d : ℤ × ℤ}
    (hz : ∀ i, z i ∈ freeGrade R (0, 0)) (hu : ∀ i, u i ∈ freeGrade R (du i))
    (hv : ∀ i, v i ∈ freeGrade R (dv i)) (hd : ∀ i, du i + dv i = d) :
    SetLike.IsHomogeneousElem (freeGrade R)
      ((∑ i, c₁ i • (z i * u i * v i)) - ∑ i, c₂ i • (z i * v i * u i)) :=
  ⟨d, Submodule.sub_mem _
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (mul_mem_freeGrade (mul_mem_freeGrade (hz i) (hu i) (zero_add _)) (hv i) (hd i)))
    (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (mul_mem_freeGrade (mul_mem_freeGrade (hz i) (hv i) (zero_add _)) (hu i)
        ((add_comm (dv i) (du i)).trans (hd i))))⟩

/-- Every defining relator `a - b` of `ToroidalAlgebra` is homogeneous under `freeGrade R`. -/
theorem isHomogeneous_rel_sub {R : Type u} [CommRing R] {q₁ q₂ q₃ : Rˣ} {gTilde : R}
    {a b : FreeAlgebra R Gen} (h : Rel R q₁ q₂ q₃ gTilde a b) :
    SetLike.IsHomogeneousElem (freeGrade R) (a - b) := by
  cases h with
  -- Inverse and commutation relators for central and Cartan generators.
  | c_mul_cInv | cInv_mul_c | kPlus_mul_kMinus | kMinus_mul_kPlus =>
    exact isHomogeneous_mul_sub_one rfl
  | c_comm | kPlus_comm | kPos_comm | kNeg_comm =>
    exact isHomogeneous_comm_sub
  -- Cleared quadratic current and Cartan-current relators.
  | e_e m n =>
    exact isHomogeneous_sum_sub_swap (d := (2, m + n + 3))
      (fun a ↦ ι_mem_freeGrade (.E (m + a))) (fun a ↦ ι_mem_freeGrade (.E (n + 3 - a)))
      fun a ↦ Prod.ext (by simp only [genDeg_e, Prod.fst_add]; norm_num)
        (by simp only [genDeg_e, Prod.snd_add]; ring)
  | f_f m n =>
    exact isHomogeneous_sum_sub_swap (d := (-2, m + n + 3))
      (fun a ↦ ι_mem_freeGrade (.F (m + a))) (fun a ↦ ι_mem_freeGrade (.F (n + 3 - a)))
      fun a ↦ Prod.ext (by simp only [genDeg_f, Prod.fst_add]; norm_num)
        (by simp only [genDeg_f, Prod.snd_add]; ring)
  | kNeg_kPos r s =>
    exact isHomogeneous_sum_sub_swap_left (d := (0, s - r + 6))
      (fun p ↦ zPowPair_mem_freeGrade R ((p.2 : ℤ) - p.1))
      (fun p ↦ modeExt_kNeg_mem_freeGrade R (r - p.1 - p.2))
      (fun p ↦ modeExt_kPos_mem_freeGrade R (s + 6 - p.1 - p.2))
      fun p ↦ Prod.ext rfl (by dsimp; ring)
  | kPos_e m n =>
    exact isHomogeneous_sum_sub_swap (d := (1, m + n + 3))
      (fun a ↦ modeExt_kPos_mem_freeGrade R (m + a)) (fun a ↦ ι_mem_freeGrade (.E (n + 3 - a)))
      fun a ↦ Prod.ext (by simp only [genDeg_e, Prod.fst_add, zero_add])
        (by simp only [genDeg_e, Prod.snd_add]; ring)
  | kNeg_e r n =>
    exact isHomogeneous_sum_sub_swap (d := (1, n - r + 3))
      (fun a ↦ mul_mem_freeGrade (zPowPair_mem_freeGrade R (r - a))
        (modeExt_kNeg_mem_freeGrade R (r - a)) (zero_add _))
      (fun a ↦ ι_mem_freeGrade (.E (n + 3 - a)))
      fun a ↦ Prod.ext (by simp only [genDeg_e, Prod.fst_add, zero_add])
        (by simp only [genDeg_e, Prod.snd_add]; ring)
  | kPos_f m n =>
    exact isHomogeneous_sum_sub_swap (d := (-1, m + n + 3))
      (fun a ↦ mul_mem_freeGrade (zPowPair_mem_freeGrade R (-(m + a)))
        (modeExt_kPos_mem_freeGrade R (m + a)) (zero_add _))
      (fun a ↦ ι_mem_freeGrade (.F (n + 3 - a)))
      fun a ↦ Prod.ext (by simp only [genDeg_f, Prod.fst_add, zero_add])
        (by simp only [genDeg_f, Prod.snd_add]; ring)
  | kNeg_f r n =>
    exact isHomogeneous_sum_sub_swap (d := (-1, n - r + 3))
      (fun a ↦ modeExt_kNeg_mem_freeGrade R (r - a)) (fun a ↦ ι_mem_freeGrade (.F (n + 3 - a)))
      fun a ↦ Prod.ext (by simp only [genDeg_f, Prod.fst_add, zero_add])
        (by simp only [genDeg_f, Prod.snd_add]; ring)
  -- Mixed commutator `[E_m, F_n] - B(m, n)` in degree `(0, m + n)`.
  | e_f m n =>
    rw [eFBracketVal_def]
    refine ⟨(0, m + n), Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ ?_)⟩
    · exact lie_mem_freeGrade (ι_mem_freeGrade (.E m)) (ι_mem_freeGrade (.F n))
        (Prod.ext (by simp only [genDeg_e, genDeg_f, Prod.fst_add]; norm_num) rfl)
    · split_ifs with hpos hzero
      · exact mul_mem_freeGrade (zPowPair_mem_freeGrade R (-n))
          (ι_mem_freeGrade (.KPos (m + n).natAbs))
          (Prod.ext rfl (by
            simp only [genDeg_kPos, Prod.snd_add, zero_add, Int.natAbs_of_nonneg (le_of_lt hpos)]))
      · refine Submodule.sub_mem _
          (mul_mem_freeGrade (zPowPair_mem_freeGrade R (-n)) (ι_mem_freeGrade (.KPos 0))
            (Prod.ext rfl (by
              simp only [genDeg_kPos, Nat.cast_zero, Prod.snd_add, add_zero, hzero])))
          (mul_mem_freeGrade (zPowPair_mem_freeGrade R (-m)) (ι_mem_freeGrade (.KNeg 0))
            (Prod.ext rfl (by
              simp only [genDeg_kNeg, Nat.cast_zero, neg_zero, Prod.snd_add, add_zero, hzero])))
      · have hneg : 0 ≤ -(m + n) := by omega
        exact Submodule.neg_mem _ (mul_mem_freeGrade (zPowPair_mem_freeGrade R (-m))
          (ι_mem_freeGrade (.KNeg (-(m + n)).natAbs))
          (Prod.ext rfl (by
            simp only [genDeg_kNeg, Prod.snd_add, zero_add]
            rw [Int.natAbs_of_nonneg hneg]; ring)))
  -- Cubic Serre relators for `E` and `F`.
  | serre_e m₁ m₂ m₃ =>
    refine ⟨(3, m₁ + m₂ + m₃), ?_⟩
    simpa only [sub_zero, Function.comp_def, show (3 : ℤ) * 1 = 3 by norm_num] using
      serreSum_mem_freeGrade (fun k ↦ ι_mem_freeGrade (R := R) (.E k)) m₁ m₂ m₃
  | serre_f m₁ m₂ m₃ =>
    refine ⟨(-3, m₁ + m₂ + m₃), ?_⟩
    simpa only [sub_zero, Function.comp_def, show (3 : ℤ) * -1 = -3 by norm_num] using
      serreSum_mem_freeGrade (fun k ↦ ι_mem_freeGrade (R := R) (.F k)) m₁ m₂ m₃

/-- Homogeneous degree-`d` piece of `ToroidalAlgebra R q₁ q₂ q₃ gTilde` for `d : ℤ × ℤ`. -/
def grade (R : Type u) [CommRing R] (q₁ q₂ q₃ : Rˣ) (gTilde : R) (d : ℤ × ℤ) :
    Submodule R (ToroidalAlgebra R q₁ q₂ q₃ gTilde) :=
  (freeGrade R d).map (mkAlgHom R q₁ q₂ q₃ gTilde).toLinearMap

/-- Unfolding equality for `grade`. -/
lemma grade_def (R : Type u) [CommRing R] (q₁ q₂ q₃ : Rˣ) (gTilde : R) (d : ℤ × ℤ) :
    grade R q₁ q₂ q₃ gTilde d = (freeGrade R d).map (mkAlgHom R q₁ q₂ q₃ gTilde).toLinearMap := by
  rfl

/-- `ToroidalAlgebra R q₁ q₂ q₃ gTilde` is internally `ℤ × ℤ`-graded by `grade`. -/
theorem isInternal_grade (R : Type u) [CommRing R] (q₁ q₂ q₃ : Rˣ) (gTilde : R) :
    DirectSum.IsInternal (grade R q₁ q₂ q₃ gTilde) := by
  have hker : Ideal.IsHomogeneous (freeGrade R)
      (RingHom.ker (mkAlgHom R q₁ q₂ q₃ gTilde)) := by
    rw [mkAlgHom_def]
    exact RingQuot.isHomogeneous_ker_mkAlgHom (freeGrade R) (Rel R q₁ q₂ q₃ gTilde)
      fun _ _ ↦ isHomogeneous_rel_sub
  exact TauCeti.GradedAlgebra.isInternal_map (freeGrade R) (mkAlgHom R q₁ q₂ q₃ gTilde)
    mkAlgHom_surjective hker

instance instGradedMonoidGrade (R : Type u) [CommRing R] (q₁ q₂ q₃ : Rˣ) (gTilde : R) :
    SetLike.GradedMonoid (grade R q₁ q₂ q₃ gTilde) where
  one_mem := ⟨1, SetLike.GradedOne.one_mem, map_one (mkAlgHom R q₁ q₂ q₃ gTilde)⟩
  mul_mem := by
    rintro d₁ d₂ _ _ ⟨a₁, ha₁, rfl⟩ ⟨a₂, ha₂, rfl⟩
    exact ⟨a₁ * a₂, SetLike.GradedMul.mul_mem ha₁ ha₂, map_mul (mkAlgHom R q₁ q₂ q₃ gTilde) a₁ a₂⟩

noncomputable instance instGradedAlgebraGrade (R : Type u) [CommRing R] (q₁ q₂ q₃ : Rˣ)
    (gTilde : R) : GradedAlgebra (grade R q₁ q₂ q₃ gTilde) :=
  (isInternal_grade R q₁ q₂ q₃ gTilde).gradedAlgebra

variable {R : Type u} [CommRing R] {q₁ q₂ q₃ : Rˣ} {gTilde : R}

/-- The current generator `eGen m` is homogeneous of degree `(1, m)`. -/
theorem eGen_mem_grade (m : ℤ) :
    (eGen m : ToroidalAlgebra R q₁ q₂ q₃ gTilde) ∈ grade R q₁ q₂ q₃ gTilde (1, m) :=
  ⟨FreeAlgebra.ι R (.E m), ι_mem_freeGrade (.E m), mkAlgHom_e m⟩

/-- The current generator `fGen n` is homogeneous of degree `(-1, n)`. -/
theorem fGen_mem_grade (n : ℤ) :
    (fGen n : ToroidalAlgebra R q₁ q₂ q₃ gTilde) ∈ grade R q₁ q₂ q₃ gTilde (-1, n) :=
  ⟨FreeAlgebra.ι R (.F n), ι_mem_freeGrade (.F n), mkAlgHom_f n⟩

/-- The positive Cartan generator `kPosGen r` is homogeneous of degree `(0, r)`. -/
theorem kPosGen_mem_grade (r : ℕ) :
    (kPosGen r : ToroidalAlgebra R q₁ q₂ q₃ gTilde) ∈ grade R q₁ q₂ q₃ gTilde (0, (r : ℤ)) :=
  ⟨FreeAlgebra.ι R (.KPos r), ι_mem_freeGrade (.KPos r), mkAlgHom_kPos r⟩

/-- The negative Cartan generator `kNegGen r` is homogeneous of degree `(0, -r)`. -/
theorem kNegGen_mem_grade (r : ℕ) :
    (kNegGen r : ToroidalAlgebra R q₁ q₂ q₃ gTilde) ∈ grade R q₁ q₂ q₃ gTilde (0, -(r : ℤ)) :=
  ⟨FreeAlgebra.ι R (.KNeg r), ι_mem_freeGrade (.KNeg r), mkAlgHom_kNeg r⟩

/-- The central generator `cGen` is homogeneous of degree `(0, 0)`. -/
theorem cGen_mem_grade :
    (cGen : ToroidalAlgebra R q₁ q₂ q₃ gTilde) ∈ grade R q₁ q₂ q₃ gTilde (0, 0) :=
  ⟨FreeAlgebra.ι R .C, ι_mem_freeGrade .C, mkAlgHom_c⟩

/-- The inverse central generator `cInvGen` is homogeneous of degree `(0, 0)`. -/
theorem cInvGen_mem_grade :
    (cInvGen : ToroidalAlgebra R q₁ q₂ q₃ gTilde) ∈ grade R q₁ q₂ q₃ gTilde (0, 0) :=
  ⟨FreeAlgebra.ι R .CInv, ι_mem_freeGrade .CInv, mkAlgHom_cInv⟩

/-- Every integer power `cZPow k` of the central generator is homogeneous of degree `(0, 0)`. -/
theorem cZPow_mem_grade (k : ℤ) :
    (cZPow k : ToroidalAlgebra R q₁ q₂ q₃ gTilde) ∈ grade R q₁ q₂ q₃ gTilde (0, 0) :=
  ⟨zPowPair (FreeAlgebra.ι R .C) (FreeAlgebra.ι R .CInv) k, zPowPair_mem_freeGrade R k, by
    rw [cZPow_def]
    exact (map_zPowPair (mkAlgHom R q₁ q₂ q₃ gTilde) _ _ k).trans (by
      rw [mkAlgHom_c, mkAlgHom_cInv])⟩

end Grading

end QuantumToroidalGl1
