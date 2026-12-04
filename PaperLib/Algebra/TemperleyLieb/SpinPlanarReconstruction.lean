module

public import PaperLib.Algebra.TemperleyLieb.SpinPlanarIntertwiner
public import PaperLib.Analysis.CStarAlgebra.MagicUnitary
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Algebra.Star.StarPolynomial
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Dimension
import TauCeti.Analysis.InnerProductSpace.HilbertSum
import TauCeti.Analysis.StarAlgebra.GNS.Bounded

/-!
# GNS Haar Reconstruction for Spin Planar Subalgebras

Self-contained Tannakian reconstruction of a magic unitary over $\mathcal{B}(\ell^2(\mathbb{N}))$
from any spin planar subalgebra `Q : SpinPlanarSubalgebra N`:

1. **Planar Haar functional on noncommutative $*$-polynomials**:
   - Word evaluation `spinWordHaar` via `spinHaarKernel Q`, reversal conjugate-symmetry, cyclic
     traciality, and linear extension to `TauCeti.StarPolynomial ℂ (Fin N × Fin N)` as a normalized
     positive functional `spinHaarFunctional Q`.
2. **Bounded GNS magic unitary and exact fixed-point recovery**:
   - Uniform operator-norm bound `1` on generators, GNS magic unitary `spinGNSMagic Q` on
     `(spinHaarFunctional Q).HilbertGNS`, and exact fixed-point identification with `Q.space k`.
3. **Separable Hilbert-sum amplification onto $\ell^2(\mathbb{N})$**:
   - Separability of the GNS Hilbert space, countable Hilbert direct-sum amplification via
     `lp.ampliation ℕ 2`, unitary transport to `lp (fun _ : ℕ ↦ ℂ) 2`, and the realization theorem
     `exists_magicUnitary_l2_fixedSpace_eq`.

## Main declarations

* `PlanarAlgebra.spinHaarKernel_rev`
* `PlanarAlgebra.isMagicUnitary_map_of_starAlgHom`
* `PlanarAlgebra.exists_magicUnitary_l2_fixedSpace_eq`
-/

public section

open Finset PaperLib.PlanarAlgebra
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace lp

namespace PlanarAlgebra

private theorem ite_true_of {α : Sort*} {p : Prop} [Decidable p] (h : p) {a b : α} :
    (if p then a else b) = a := by
  simp [h]

private theorem ite_false_of {α : Sort*} {p : Prop} [Decidable p] (h : ¬ p) {a b : α} :
    (if p then a else b) = b := by
  simp [h]

section WordHaarCalculus

/-- Reversal conjugate-symmetry of `PlanarAlgebra.spinHaarKernel` induced by closure of `Q` under
`PaperLib.PlanarAlgebra.spinStar`: `H_k(j ∘ rev, i ∘ rev) = star (H_k(j, i))`. -/
theorem spinHaarKernel_rev {N k : ℕ} (Q : SpinPlanarSubalgebra N)
    (j i : Fin k → Fin N) :
    spinHaarKernel Q k (j ∘ Fin.rev) (i ∘ Fin.rev) = star (spinHaarKernel Q k j i) := by
  let z : SpinBox N k :=
    spinProj Q k (spinDelta N k (i ∘ Fin.rev)) - spinStar N k (spinProj Q k (spinDelta N k i))
  have hz_mem : z ∈ Q.space k :=
    (Q.space k).sub_mem (spinProj_mem Q k _) (Q.star_mem (spinProj_mem Q k _))
  have horth : ∀ u ∈ Q.space k, (∑ l : Fin k → Fin N, star (u l) * z l) = 0 := by
    intro u hu
    dsimp only [z, Pi.sub_apply]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    have h1 : (∑ l : Fin k → Fin N,
        star (u l) * spinProj Q k (spinDelta N k (i ∘ Fin.rev)) l) = star (u (i ∘ Fin.rev)) := by
      rw [← sum_star_spinProj_mul Q k u, (spinProj_eq_self_iff Q k u).mpr hu,
        Fintype.sum_eq_single (i ∘ Fin.rev)]
      · simp [spinDelta_apply]
      · intro l hl
        simp [spinDelta_apply, hl]
    have h2 : (∑ l : Fin k → Fin N,
        star (u l) * spinStar N k (spinProj Q k (spinDelta N k i)) l) = star (u (i ∘ Fin.rev)) := by
      let revEq : (Fin k → Fin N) ≃ (Fin k → Fin N) :=
        { toFun := fun l ↦ l ∘ Fin.rev
          invFun := fun l ↦ l ∘ Fin.rev
          left_inv := fun l ↦ by
            funext r
            simp
          right_inv := fun l ↦ by
            funext r
            simp }
      have hrew : (∑ l : Fin k → Fin N,
          star (u l) * spinStar N k (spinProj Q k (spinDelta N k i)) l) =
          ∑ l' : Fin k → Fin N,
            star (u (l' ∘ Fin.rev)) * star (spinProj Q k (spinDelta N k i) l') := by
        refine (Fintype.sum_equiv revEq _ _ fun l' ↦ ?_).symm
        dsimp only [revEq, Equiv.coe_fn_mk]
        rw [spinStar_apply]
        have hrr : ((l' ∘ Fin.rev) ∘ Fin.rev) = l' := by
          funext r
          simp
        rw [hrr]
      have hsu : spinStar N k u ∈ Q.space k := Q.star_mem hu
      have hpair : (∑ l' : Fin k → Fin N,
          star (spinStar N k u l') * spinProj Q k (spinDelta N k i) l') = u (i ∘ Fin.rev) := by
        rw [← sum_star_spinProj_mul Q k (spinStar N k u),
          (spinProj_eq_self_iff Q k _).mpr hsu, Fintype.sum_eq_single i]
        · simp [spinDelta_apply, spinStar_apply]
        · intro l' hl'
          simp [spinDelta_apply, hl']
      rw [hrew]
      have hconj := congrArg star hpair
      rw [star_sum] at hconj
      refine (Finset.sum_congr rfl fun l' _ ↦ ?_).trans hconj
      rw [spinStar_apply, star_mul, star_star, mul_comm]
    rw [h1, h2, sub_self]
  have hzz := horth z hz_mem
  have hz_zero : ∀ l : Fin k → Fin N, z l = 0 := by
    intro l
    have hre0 : (∑ l' : Fin k → Fin N, ‖z l'‖ ^ 2) = 0 := by
      have hre := congrArg Complex.re hzz
      rw [Complex.zero_re, Complex.re_sum] at hre
      refine (Finset.sum_congr rfl fun l' _ ↦ ?_).trans hre
      have hsq : star (z l') * z l' = Complex.ofReal (‖z l'‖ ^ 2) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
      rw [hsq, Complex.ofReal_re]
    have hle : ‖z l‖ ^ 2 ≤ ∑ l' : Fin k → Fin N, ‖z l'‖ ^ 2 :=
      Finset.single_le_sum (fun l' _ ↦ sq_nonneg ‖z l'‖) (Finset.mem_univ l)
    have hsq0 : ‖z l‖ ^ 2 = 0 := le_antisymm (hre0 ▸ hle) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hval := sub_eq_zero.mp (hz_zero (j ∘ Fin.rev))
  rw [spinHaarKernel_def, hval, spinStar_apply]
  have hrr : ((j ∘ Fin.rev) ∘ Fin.rev) = j := by
    funext r
    simp
  rw [hrr, spinHaarKernel_def]

private def leftWordTuple {N : ℕ} (w : List (Fin N × Fin N)) : Fin w.length → Fin N :=
  fun r ↦ (w[r.1]'r.2).1

private def rightWordTuple {N : ℕ} (w : List (Fin N × Fin N)) : Fin w.length → Fin N :=
  fun r ↦ (w[r.1]'r.2).2

private noncomputable def spinWordHaar {N : ℕ} (Q : SpinPlanarSubalgebra N)
    (w : List (Fin N × Fin N)) : ℂ :=
  spinHaarKernel Q w.length (leftWordTuple w) (rightWordTuple w)

private theorem spinHaarKernel_congr {N : ℕ} (Q : SpinPlanarSubalgebra N)
    {k₁ k₂ : ℕ} (hk : k₁ = k₂)
    {j₁ : Fin k₁ → Fin N} {j₂ : Fin k₂ → Fin N}
    {i₁ : Fin k₁ → Fin N} {i₂ : Fin k₂ → Fin N}
    (hj : ∀ r : Fin k₁, j₁ r = j₂ (Fin.cast hk r))
    (hi : ∀ r : Fin k₁, i₁ r = i₂ (Fin.cast hk r)) :
    spinHaarKernel Q k₁ j₁ i₁ = spinHaarKernel Q k₂ j₂ i₂ := by
  subst hk
  have hj' : j₁ = j₂ := funext hj
  have hi' : i₁ = i₂ := funext hi
  rw [hj', hi']

private theorem spinWordHaar_nil {N : ℕ} (Q : SpinPlanarSubalgebra N) :
    spinWordHaar Q [] = 1 :=
  spinHaarKernel_of_eq_zero Q rfl _ _

private theorem list_getElem_eq_of_idx_eq {α : Type*} (u : List α)
    {a b : ℕ} (ha : a < u.length) (hb : b < u.length) (hab : a = b) :
    u[a]'ha = u[b]'hb := by
  subst hab
  rfl

private theorem spinWordHaar_reverse {N : ℕ} (Q : SpinPlanarSubalgebra N)
    (w : List (Fin N × Fin N)) :
    spinWordHaar Q w.reverse = star (spinWordHaar Q w) := by
  rw [spinWordHaar, spinWordHaar, ← spinHaarKernel_rev Q]
  refine spinHaarKernel_congr Q (List.length_reverse) (fun r ↦ ?_) (fun r ↦ ?_)
  · dsimp only [leftWordTuple, Function.comp_apply, Fin.cast, Fin.rev]
    rw [List.getElem_reverse]
    exact congrArg Prod.fst (list_getElem_eq_of_idx_eq w _ _ (by omega))
  · dsimp only [rightWordTuple, Function.comp_apply, Fin.cast, Fin.rev]
    rw [List.getElem_reverse]
    exact congrArg Prod.snd (list_getElem_eq_of_idx_eq w _ _ (by omega))

private theorem wordTuple_cons_eq_append_singleton {N : ℕ} (proj : Fin N × Fin N → Fin N)
    (p : Fin N × Fin N) (v : List (Fin N × Fin N)) (r : Fin (v ++ [p]).length) :
    Fin.snoc (α := fun _ ↦ Fin N) (Fin.tail fun s : Fin (v.length + 1) ↦ proj (p :: v)[s.1])
      (proj (p :: v)[0]) (Fin.cast (by simp) r) =
      proj (v ++ [p])[r.1] := by
  have hlen : (v ++ [p]).length = v.length + 1 := by simp
  have hr_lt : r.1 < v.length + 1 := hlen ▸ r.2
  by_cases hr : r.1 < v.length
  · have hc : Fin.cast hlen r = Fin.castSucc ⟨r.1, hr⟩ := Fin.ext rfl
    rw [hc, Fin.snoc_castSucc (α := fun _ ↦ Fin N)]
    simp [Fin.tail, List.getElem_append_left hr]
  · have hc : Fin.cast hlen r = Fin.last v.length := by
      apply Fin.ext
      dsimp only [Fin.cast, Fin.last]
      omega
    have hr_eq : r.1 = v.length := by omega
    rw [hc, Fin.snoc_last (α := fun _ ↦ Fin N)]
    simp [hr_eq]

private theorem spinWordHaar_cons_eq_append_singleton {N : ℕ} (Q : SpinPlanarSubalgebra N)
    (p : Fin N × Fin N) (v : List (Fin N × Fin N)) :
    spinWordHaar Q (p :: v) = spinWordHaar Q (v ++ [p]) := by
  rw [spinWordHaar, spinWordHaar]
  change spinHaarKernel Q (v.length + 1) (leftWordTuple (p :: v)) (rightWordTuple (p :: v)) = _
  rw [← spinHaarKernel_rotate Q (leftWordTuple (p :: v)) (rightWordTuple (p :: v))]
  refine (spinHaarKernel_congr Q (by simp)
    (fun r ↦ (wordTuple_cons_eq_append_singleton Prod.fst p v r).symm)
    (fun r ↦ (wordTuple_cons_eq_append_singleton Prod.snd p v r).symm)).symm

private theorem spinWordHaar_append_comm {N : ℕ} (Q : SpinPlanarSubalgebra N) :
    ∀ (w₁ w₂ : List (Fin N × Fin N)), spinWordHaar Q (w₁ ++ w₂) = spinWordHaar Q (w₂ ++ w₁)
  | [], w₂ => by simp
  | p :: u, w₂ => by
    calc spinWordHaar Q ((p :: u) ++ w₂)
        = spinWordHaar Q (p :: (u ++ w₂)) := rfl
      _ = spinWordHaar Q ((u ++ w₂) ++ [p]) :=
          spinWordHaar_cons_eq_append_singleton Q p (u ++ w₂)
      _ = spinWordHaar Q (u ++ (w₂ ++ [p])) := by rw [List.append_assoc]
      _ = spinWordHaar Q ((w₂ ++ [p]) ++ u) := spinWordHaar_append_comm Q u (w₂ ++ [p])
      _ = spinWordHaar Q (w₂ ++ (p :: u)) := by simp [List.append_assoc]

private theorem wordTuple_append_singleton {N : ℕ} (proj : Fin N × Fin N → Fin N)
    (w : List (Fin N × Fin N)) (p : Fin N × Fin N) (r : Fin (w ++ [p]).length) :
    proj (w ++ [p])[r.1] =
      Fin.snoc (α := fun _ ↦ Fin N) (fun s : Fin w.length ↦ proj w[s.1]) (proj p)
        (Fin.cast (by simp) r) := by
  have hlen : (w ++ [p]).length = w.length + 1 := by simp
  have hr_lt : r.1 < w.length + 1 := hlen ▸ r.2
  by_cases hr : r.1 < w.length
  · have hc : Fin.cast hlen r = Fin.castSucc ⟨r.1, hr⟩ := Fin.ext rfl
    rw [hc, Fin.snoc_castSucc (α := fun _ ↦ Fin N), List.getElem_append_left hr]
  · have hc : Fin.cast hlen r = Fin.last w.length := by
      apply Fin.ext
      dsimp only [Fin.cast, Fin.last]
      omega
    have hr_eq : r.1 = w.length := by omega
    rw [hc, Fin.snoc_last (α := fun _ ↦ Fin N)]
    simp [hr_eq]

private theorem spinWordHaar_append_singleton {N : ℕ} (Q : SpinPlanarSubalgebra N)
    (w : List (Fin N × Fin N)) (a b : Fin N) :
    spinWordHaar Q (w ++ [(a, b)]) =
      spinHaarKernel Q (w.length + 1)
        (Fin.snoc (leftWordTuple w) a) (Fin.snoc (rightWordTuple w) b) := by
  rw [spinWordHaar]
  exact spinHaarKernel_congr Q (by simp)
    (wordTuple_append_singleton Prod.fst w (a, b))
    (wordTuple_append_singleton Prod.snd w (a, b))

private theorem sum_spinWordHaar_append_right {N : ℕ} (Q : SpinPlanarSubalgebra N)
    (w : List (Fin N × Fin N)) (a : Fin N) :
    (∑ b : Fin N, spinWordHaar Q (w ++ [(a, b)])) = spinWordHaar Q w := by
  simp_rw [spinWordHaar_append_singleton]
  exact sum_spinHaarKernel_snoc_right Q (leftWordTuple w) (rightWordTuple w) a

private theorem sum_spinWordHaar_append_left {N : ℕ} (Q : SpinPlanarSubalgebra N)
    (w : List (Fin N × Fin N)) (b : Fin N) :
    (∑ a : Fin N, spinWordHaar Q (w ++ [(a, b)])) = spinWordHaar Q w := by
  simp_rw [spinWordHaar_append_singleton]
  exact sum_spinHaarKernel_snoc_left Q (leftWordTuple w) (rightWordTuple w) b

private theorem wordTuple_snoc_append_singleton {N : ℕ} (proj : Fin N × Fin N → Fin N)
    (w : List (Fin N × Fin N)) (p q : Fin N × Fin N)
    (r : Fin ((w ++ [p]).length + 1)) :
    Fin.snoc (α := fun _ ↦ Fin N) (fun s : Fin (w ++ [p]).length ↦ proj (w ++ [p])[s.1])
      (proj q) r =
      Fin.snoc (α := fun _ ↦ Fin N)
        (Fin.snoc (α := fun _ ↦ Fin N) (fun s : Fin w.length ↦ proj w[s.1]) (proj p)) (proj q)
        (Fin.cast (by simp) r) := by
  have hlen1 : (w ++ [p]).length = w.length + 1 := by simp
  have hlen2 : (w ++ [p]).length + 1 = w.length + 2 := by simp
  have hr_lt : r.1 < w.length + 2 := hlen2 ▸ r.2
  by_cases hr1 : r.1 < (w ++ [p]).length
  · have hr1' : r.1 < w.length + 1 := hlen1 ▸ hr1
    have he1 : r = Fin.castSucc ⟨r.1, hr1⟩ := Fin.ext rfl
    have he2 : Fin.cast hlen2 r = Fin.castSucc ⟨r.1, hr1'⟩ := Fin.ext rfl
    conv_lhs => rw [he1]
    conv_rhs => rw [he2]
    rw [Fin.snoc_castSucc (α := fun _ ↦ Fin N), Fin.snoc_castSucc (α := fun _ ↦ Fin N)]
    exact wordTuple_append_singleton proj w p ⟨r.1, hr1⟩
  · have he1 : r = Fin.last (w ++ [p]).length := by
      apply Fin.ext
      dsimp only [Fin.last]
      omega
    have he2 : Fin.cast hlen2 r = Fin.last (w.length + 1) := by
      apply Fin.ext
      dsimp only [Fin.cast, Fin.last]
      omega
    conv_lhs => rw [he1]
    conv_rhs => rw [he2]
    rw [Fin.snoc_last (α := fun _ ↦ Fin N), Fin.snoc_last (α := fun _ ↦ Fin N)]

private theorem spinWordHaar_append_two_right {N : ℕ} (Q : SpinPlanarSubalgebra N)
    (w : List (Fin N × Fin N)) (a b c : Fin N) :
    spinWordHaar Q (w ++ [(a, b), (a, c)]) =
      if b = c then spinWordHaar Q (w ++ [(a, b)]) else 0 := by
  have hassoc : w ++ [(a, b), (a, c)] = (w ++ [(a, b)]) ++ [(a, c)] := by simp
  rw [hassoc, spinWordHaar_append_singleton, spinWordHaar_append_singleton]
  have h1 : spinHaarKernel Q ((w ++ [(a, b)]).length + 1)
      (Fin.snoc (leftWordTuple (w ++ [(a, b)])) a)
      (Fin.snoc (rightWordTuple (w ++ [(a, b)])) c) =
      spinHaarKernel Q (w.length + 2)
        (Fin.snoc (Fin.snoc (leftWordTuple w) a) a)
        (Fin.snoc (Fin.snoc (rightWordTuple w) b) c) :=
    spinHaarKernel_congr Q (by simp)
      (wordTuple_snoc_append_singleton Prod.fst w (a, b) (a, c))
      (wordTuple_snoc_append_singleton Prod.snd w (a, b) (a, c))
  rw [h1, spinHaarKernel_snoc_snoc_right]

private theorem spinWordHaar_append_two_left {N : ℕ} (Q : SpinPlanarSubalgebra N)
    (w : List (Fin N × Fin N)) (a c b : Fin N) :
    spinWordHaar Q (w ++ [(a, b), (c, b)]) =
      if a = c then spinWordHaar Q (w ++ [(a, b)]) else 0 := by
  have hassoc : w ++ [(a, b), (c, b)] = (w ++ [(a, b)]) ++ [(c, b)] := by simp
  rw [hassoc, spinWordHaar_append_singleton, spinWordHaar_append_singleton]
  have h1 : spinHaarKernel Q ((w ++ [(a, b)]).length + 1)
      (Fin.snoc (leftWordTuple (w ++ [(a, b)])) c)
      (Fin.snoc (rightWordTuple (w ++ [(a, b)])) b) =
      spinHaarKernel Q (w.length + 2)
        (Fin.snoc (Fin.snoc (leftWordTuple w) a) c)
        (Fin.snoc (Fin.snoc (rightWordTuple w) b) b) :=
    spinHaarKernel_congr Q (by simp)
      (wordTuple_snoc_append_singleton Prod.fst w (a, b) (c, b))
      (wordTuple_snoc_append_singleton Prod.snd w (a, b) (c, b))
  rw [h1, spinHaarKernel_snoc_snoc_left]

end WordHaarCalculus

section StarPolynomialHaarFunctional

private noncomputable def wordAlgHom (N : ℕ) :
    TauCeti.StarPolynomial ℂ (Fin N × Fin N) →ₐ[ℂ]
      MonoidAlgebra ℂ (FreeMonoid (Fin N × Fin N)) :=
  (FreeAlgebra.lift ℂ fun x : (Fin N × Fin N) × Bool ↦
    MonoidAlgebra.single (FreeMonoid.of x.1) (1 : ℂ)).comp
    (TauCeti.StarPolynomial.toFreeAlgebra ℂ (Fin N × Fin N)).toAlgHom

private theorem wordAlgHom_X {N : ℕ} (p : Fin N × Fin N) :
    wordAlgHom N (TauCeti.StarPolynomial.X p) = MonoidAlgebra.single (FreeMonoid.of p) 1 := by
  simp [wordAlgHom]

private theorem wordAlgHom_star_X {N : ℕ} (p : Fin N × Fin N) :
    wordAlgHom N (star (TauCeti.StarPolynomial.X p)) =
      MonoidAlgebra.single (FreeMonoid.of p) 1 := by
  simp [wordAlgHom]

private noncomputable def monoidRevHom (N : ℕ) :
    MonoidAlgebra ℂ (FreeMonoid (Fin N × Fin N)) →ₐ[ℂ]
      (MonoidAlgebra ℂ (FreeMonoid (Fin N × Fin N)))ᵐᵒᵖ :=
  MonoidAlgebra.lift ℂ (MonoidAlgebra ℂ (FreeMonoid (Fin N × Fin N)))ᵐᵒᵖ
    (FreeMonoid (Fin N × Fin N))
    (FreeMonoid.lift fun p : Fin N × Fin N ↦
      MulOpposite.op (MonoidAlgebra.single (FreeMonoid.of p) (1 : ℂ)))

private noncomputable def monoidStar {N : ℕ}
    (x : MonoidAlgebra ℂ (FreeMonoid (Fin N × Fin N))) :
    MonoidAlgebra ℂ (FreeMonoid (Fin N × Fin N)) :=
  MonoidAlgebra.mapRingHom (FreeMonoid (Fin N × Fin N)) (starRingEnd ℂ)
    (monoidRevHom N x).unop

private theorem monoidStar_add {N : ℕ}
    (x y : MonoidAlgebra ℂ (FreeMonoid (Fin N × Fin N))) :
    monoidStar (x + y) = monoidStar x + monoidStar y := by
  simp [monoidStar]

private theorem monoidStar_mul {N : ℕ}
    (x y : MonoidAlgebra ℂ (FreeMonoid (Fin N × Fin N))) :
    monoidStar (x * y) = monoidStar y * monoidStar x := by
  simp [monoidStar]

private theorem monoidStar_algebraMap {N : ℕ} (r : ℂ) :
    monoidStar (N := N) (algebraMap ℂ _ r) = algebraMap ℂ _ (star r) := by
  simp only [monoidStar, AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op]
  have h1 : (algebraMap ℂ (MonoidAlgebra ℂ (FreeMonoid (Fin N × Fin N))) r) =
      MonoidAlgebra.single 1 r := rfl
  have h2 : (algebraMap ℂ (MonoidAlgebra ℂ (FreeMonoid (Fin N × Fin N))) (star r)) =
      MonoidAlgebra.single 1 (star r) := rfl
  rw [h1, h2, MonoidAlgebra.mapRingHom_single, starRingEnd_apply]

private theorem monoidStar_sum {N : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → MonoidAlgebra ℂ (FreeMonoid (Fin N × Fin N))) :
    monoidStar (∑ t ∈ s, g t) = ∑ t ∈ s, monoidStar (g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monoidStar]
  | insert a s ha ih => rw [Finset.sum_insert ha, monoidStar_add, ih, Finset.sum_insert ha]

private theorem monoidStar_single {N : ℕ} (w : FreeMonoid (Fin N × Fin N)) (c : ℂ) :
    monoidStar (MonoidAlgebra.single w c) =
      MonoidAlgebra.single (FreeMonoid.ofList w.toList.reverse) (star c) := by
  have h1 : MonoidAlgebra.single w c = algebraMap ℂ _ c * MonoidAlgebra.single w 1 := by
    change MonoidAlgebra.single w c = MonoidAlgebra.single 1 c * MonoidAlgebra.single w 1
    rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]
  rw [h1, monoidStar_mul, monoidStar_algebraMap]
  have hword : ∀ l : List (Fin N × Fin N),
      monoidStar (MonoidAlgebra.single (FreeMonoid.ofList l) (1 : ℂ)) =
        MonoidAlgebra.single (FreeMonoid.ofList l.reverse) 1 := by
    intro l
    induction l with
    | nil =>
      change monoidStar (1 : MonoidAlgebra ℂ (FreeMonoid (Fin N × Fin N))) = 1
      simp [monoidStar]
    | cons p u ih =>
      rw [FreeMonoid.ofList_cons, ← mul_one (1 : ℂ), ← MonoidAlgebra.single_mul_single,
        monoidStar_mul, ih]
      have hp : monoidStar (MonoidAlgebra.single (FreeMonoid.of p) (1 : ℂ)) =
          MonoidAlgebra.single (FreeMonoid.of p) 1 := by
        rw [monoidStar, monoidRevHom, MonoidAlgebra.lift_single, one_smul, FreeMonoid.lift_eval_of,
          MulOpposite.unop_op, MonoidAlgebra.mapRingHom_single, map_one]
      rw [hp, MonoidAlgebra.single_mul_single, mul_one, List.reverse_cons,
        FreeMonoid.ofList_append, FreeMonoid.ofList_singleton]
  have hw := hword w.toList
  rw [FreeMonoid.ofList_toList] at hw
  rw [hw, ← Algebra.commutes (star c)]
  change MonoidAlgebra.single 1 (star c) *
      MonoidAlgebra.single (FreeMonoid.ofList w.toList.reverse) 1 = _
  rw [MonoidAlgebra.single_mul_single, one_mul, mul_one]

private theorem wordAlgHom_star {N : ℕ} (f : TauCeti.StarPolynomial ℂ (Fin N × Fin N)) :
    wordAlgHom N (star f) = monoidStar (wordAlgHom N f) := by
  induction f with
  | algebraMap r =>
    have hst : star (algebraMap ℂ (TauCeti.StarPolynomial ℂ (Fin N × Fin N)) r) =
        algebraMap ℂ _ (star r) := by
      rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]
    rw [hst, AlgHom.commutes, AlgHom.commutes, monoidStar_algebraMap]
  | X p =>
    rw [wordAlgHom_star_X, wordAlgHom_X, monoidStar_single]
    simp
  | star_X p =>
    rw [star_star, wordAlgHom_X, wordAlgHom_star_X, monoidStar_single]
    simp
  | mul f g hf hg =>
    rw [star_mul, map_mul, map_mul, hf, hg, monoidStar_mul]
  | add f g hf hg =>
    rw [star_add, map_add, map_add, hf, hg, monoidStar_add]

private noncomputable def spinMonoidLinear {N : ℕ} (Q : SpinPlanarSubalgebra N) :
    MonoidAlgebra ℂ (FreeMonoid (Fin N × Fin N)) →ₗ[ℂ] ℂ :=
  (Finsupp.linearCombination ℂ fun w : FreeMonoid (Fin N × Fin N) ↦ spinWordHaar Q w.toList).comp
    (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

private theorem spinMonoidLinear_single {N : ℕ} (Q : SpinPlanarSubalgebra N)
    (w : FreeMonoid (Fin N × Fin N)) (c : ℂ) :
    spinMonoidLinear Q (MonoidAlgebra.single w c) = c * spinWordHaar Q w.toList := by
  dsimp only [spinMonoidLinear, LinearMap.comp_apply, LinearEquiv.coe_coe]
  change Finsupp.linearCombination ℂ (fun w : FreeMonoid (Fin N × Fin N) ↦ spinWordHaar Q w.toList)
    (Finsupp.single w c) = _
  rw [Finsupp.linearCombination_single, smul_eq_mul]

private theorem spinMonoidLinear_monoidStar {N : ℕ} (Q : SpinPlanarSubalgebra N)
    (x : MonoidAlgebra ℂ (FreeMonoid (Fin N × Fin N))) :
    spinMonoidLinear Q (monoidStar x) = star (spinMonoidLinear Q x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero =>
    have hz : monoidStar (0 : MonoidAlgebra ℂ (FreeMonoid (Fin N × Fin N))) = 0 := by
      simp [monoidStar]
    rw [hz, map_zero, star_zero]
  | add x y hx hy =>
    rw [monoidStar_add, map_add, map_add, star_add, hx, hy]
  | single w c =>
    rw [monoidStar_single, spinMonoidLinear_single, spinMonoidLinear_single,
      FreeMonoid.toList_ofList, spinWordHaar_reverse, star_mul, mul_comm]

private theorem spinMonoidLinear_mul_comm {N : ℕ} (Q : SpinPlanarSubalgebra N)
    (x y : MonoidAlgebra ℂ (FreeMonoid (Fin N × Fin N))) :
    spinMonoidLinear Q (x * y) = spinMonoidLinear Q (y * x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ h₁ h₂ => rw [add_mul, mul_add, map_add, map_add, h₁, h₂]
  | single w₁ c₁ =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ h₁ h₂ => rw [mul_add, add_mul, map_add, map_add, h₁, h₂]
    | single w₂ c₂ =>
      rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single,
        spinMonoidLinear_single, spinMonoidLinear_single, FreeMonoid.toList_mul,
        FreeMonoid.toList_mul, spinWordHaar_append_comm, mul_comm c₁ c₂]

private def tupleToWord {N k : ℕ} (j i : Fin k → Fin N) : FreeMonoid (Fin N × Fin N) :=
  FreeMonoid.ofList (List.ofFn fun r : Fin k ↦ (j r, i r))

private theorem tupleToWord_left_right {N : ℕ} (w : FreeMonoid (Fin N × Fin N)) :
    tupleToWord (leftWordTuple w.toList) (rightWordTuple w.toList) = w := by
  apply FreeMonoid.ext
  rw [tupleToWord, FreeMonoid.toList_ofList]
  refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
  simp [leftWordTuple, rightWordTuple]

private theorem spinWordHaar_reverse_append_tupleToWord {N k₁ k₂ : ℕ}
    (Q : SpinPlanarSubalgebra N)
    (j₁ i₁ : Fin k₁ → Fin N) (j₂ i₂ : Fin k₂ → Fin N) :
    spinWordHaar Q ((tupleToWord j₁ i₁).toList.reverse ++ (tupleToWord j₂ i₂).toList) =
      spinHaarKernel Q (k₁ + k₂)
        (Fin.append (j₁ ∘ Fin.rev) j₂) (Fin.append (i₁ ∘ Fin.rev) i₂) := by
  rw [spinWordHaar]
  have hlen : ((tupleToWord j₁ i₁).toList.reverse ++ (tupleToWord j₂ i₂).toList).length =
      k₁ + k₂ := by
    simp [tupleToWord]
  refine spinHaarKernel_congr Q hlen (fun r ↦ ?_) (fun r ↦ ?_)
  · dsimp only [leftWordTuple, Fin.cast]
    by_cases hr : r.1 < k₁
    · have hr' : r.1 < (tupleToWord j₁ i₁).toList.reverse.length := by
        simpa [tupleToWord] using hr
      have hc : (⟨r.1, by omega⟩ : Fin (k₁ + k₂)) = Fin.castAdd k₂ ⟨r.1, hr⟩ := Fin.ext rfl
      rw [hc, Fin.append_left, List.getElem_append_left hr']
      simp only [tupleToWord, FreeMonoid.toList_ofList, List.getElem_reverse, List.length_ofFn,
        List.getElem_ofFn, Fin.rev, Function.comp_apply]
      congr 1
      apply Fin.ext
      dsimp only
      omega
    · have hr' : ¬ r.1 < (tupleToWord j₁ i₁).toList.reverse.length := by
        simpa [tupleToWord] using hr
      have hc : (⟨r.1, by omega⟩ : Fin (k₁ + k₂)) =
          Fin.natAdd k₁ ⟨r.1 - k₁, by omega⟩ := by
        apply Fin.ext
        simp only [Fin.val_natAdd]
        omega
      rw [hc, Fin.append_right, List.getElem_append_right (Nat.le_of_not_lt hr')]
      simp [tupleToWord]
  · dsimp only [rightWordTuple, Fin.cast]
    by_cases hr : r.1 < k₁
    · have hr' : r.1 < (tupleToWord j₁ i₁).toList.reverse.length := by
        simpa [tupleToWord] using hr
      have hc : (⟨r.1, by omega⟩ : Fin (k₁ + k₂)) = Fin.castAdd k₂ ⟨r.1, hr⟩ := Fin.ext rfl
      rw [hc, Fin.append_left, List.getElem_append_left hr']
      simp only [tupleToWord, FreeMonoid.toList_ofList, List.getElem_reverse, List.length_ofFn,
        List.getElem_ofFn, Fin.rev, Function.comp_apply]
      congr 1
      apply Fin.ext
      dsimp only
      omega
    · have hr' : ¬ r.1 < (tupleToWord j₁ i₁).toList.reverse.length := by
        simpa [tupleToWord] using hr
      have hc : (⟨r.1, by omega⟩ : Fin (k₁ + k₂)) =
          Fin.natAdd k₁ ⟨r.1 - k₁, by omega⟩ := by
        apply Fin.ext
        simp only [Fin.val_natAdd]
        omega
      rw [hc, Fin.append_right, List.getElem_append_right (Nat.le_of_not_lt hr')]
      simp [tupleToWord]

private noncomputable def spinHaarFunctional {N : ℕ} (Q : SpinPlanarSubalgebra N) :
    TauCeti.StarPositiveFunctional (TauCeti.StarPolynomial ℂ (Fin N × Fin N)) where
  toLinearMap := (spinMonoidLinear Q).comp (wordAlgHom N).toLinearMap
  square_nonneg f := by
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    let x := wordAlgHom N f
    have hmap : wordAlgHom N (star f * f) = monoidStar x * x := by
      rw [map_mul, wordAlgHom_star]
    rw [hmap]
    have hself : spinMonoidLinear Q (monoidStar x * x) =
        star (spinMonoidLinear Q (monoidStar x * x)) := by
      have hinv : monoidStar (monoidStar x) = x := by
        rw [← wordAlgHom_star, ← wordAlgHom_star, star_star]
      rw [← spinMonoidLinear_monoidStar, monoidStar_mul, hinv]
    have him : (spinMonoidLinear Q (monoidStar x * x)).im = 0 := by
      have him_eq := congrArg Complex.im hself
      simp only [Complex.star_def, Complex.conj_im] at him_eq
      linarith
    let M : ℕ := x.coeff.support.sup fun w ↦ w.toList.length
    let α : ∀ k : Fin (M + 1), (Fin k.1 → Fin N) → (Fin k.1 → Fin N) → ℂ :=
      fun k j i ↦ x.coeff (tupleToWord j i)
    have hx_sum : x =
        ∑ k : Fin (M + 1), ∑ j : Fin k.1 → Fin N, ∑ i : Fin k.1 → Fin N,
          MonoidAlgebra.single (tupleToWord j i) (α k j i) := by
      classical
      apply MonoidAlgebra.coeff_injective
      ext w
      have hcoe_sum : ∀ {ι : Type} (s : Finset ι)
          (g : ι → FreeMonoid (Fin N × Fin N) →₀ ℂ),
          (∑ t ∈ s, g t) w = ∑ t ∈ s, g t w := by
        intro ι s g
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
      simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single]
      rw [hcoe_sum]
      conv_rhs =>
        enter [2, k]
        rw [hcoe_sum]
        enter [2, j]
        rw [hcoe_sum]
      simp only [Finsupp.single_apply]
      by_cases hw : w ∈ x.coeff.support
      · have hle : w.toList.length ≤ M :=
          Finset.le_sup (f := fun u : FreeMonoid _ ↦ u.toList.length) hw
        let kw : Fin (M + 1) := ⟨w.toList.length, Nat.lt_succ_of_le hle⟩
        rw [Fintype.sum_eq_single kw]
        · rw [Fintype.sum_eq_single (leftWordTuple w.toList)]
          · rw [Fintype.sum_eq_single (rightWordTuple w.toList)]
            · rw [ite_true_of (tupleToWord_left_right w)]
              dsimp only [α, kw]
              rw [tupleToWord_left_right]
            · intro i hi
              have hne : tupleToWord (leftWordTuple w.toList) i ≠ w := fun h ↦ hi (by
                funext r
                have hr := congrArg (fun u : FreeMonoid _ ↦ u.toList[r.1]?) h.symm
                have hopt : some (w.toList[r.1]'r.2) = some (leftWordTuple w.toList r, i r) := by
                  simpa [tupleToWord, r.2] using hr
                exact (congrArg Prod.snd (Option.some.inj hopt)).symm)
              rw [ite_false_of hne]
          · intro j hj
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            have hne : tupleToWord j i ≠ w := fun h ↦ hj (by
              funext r
              have hr := congrArg (fun u : FreeMonoid _ ↦ u.toList[r.1]?) h.symm
              have hopt : some (w.toList[r.1]'r.2) = some (j r, i r) := by
                simpa [tupleToWord, r.2] using hr
              exact (congrArg Prod.fst (Option.some.inj hopt)).symm)
            rw [ite_false_of hne]
        · intro k hk
          refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
          have hne : tupleToWord j i ≠ w := fun h ↦ hk (Fin.ext (by
            have hl := congrArg (fun u : FreeMonoid _ ↦ u.toList.length) h.symm
            simpa [tupleToWord, kw] using hl.symm))
          rw [ite_false_of hne]
      · have hx0 : x.coeff w = 0 := Finsupp.notMem_support_iff.mp hw
        rw [hx0]
        symm
        refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦
          Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases heq : tupleToWord j i = w
        · subst heq
          rw [ite_true_of rfl]
          exact hx0
        · rw [ite_false_of heq]
    have hstar_sum : monoidStar x =
        ∑ k : Fin (M + 1), ∑ j : Fin k.1 → Fin N, ∑ i : Fin k.1 → Fin N,
          MonoidAlgebra.single (FreeMonoid.ofList (tupleToWord j i).toList.reverse)
            (star (α k j i)) := by
      conv_lhs => rw [hx_sum]
      rw [monoidStar_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [monoidStar_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [monoidStar_sum]
      exact Finset.sum_congr rfl fun i _ ↦ monoidStar_single _ _
    have hval : spinMonoidLinear Q (monoidStar x * x) =
        ∑ k₁ : Fin (M + 1), ∑ k₂ : Fin (M + 1),
          ∑ j₁ : Fin k₁.1 → Fin N, ∑ i₁ : Fin k₁.1 → Fin N,
          ∑ j₂ : Fin k₂.1 → Fin N, ∑ i₂ : Fin k₂.1 → Fin N,
            star (α k₁ j₁ i₁) * α k₂ j₂ i₂ *
              spinHaarKernel Q (k₁.1 + k₂.1)
                (Fin.append (j₁ ∘ Fin.rev) j₂) (Fin.append (i₁ ∘ Fin.rev) i₂) := by
      conv_lhs => rw [hstar_sum, hx_sum]
      simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      conv_lhs =>
        enter [2, j₁]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun j₁ _ ↦
        Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
          Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [MonoidAlgebra.single_mul_single, spinMonoidLinear_single, FreeMonoid.toList_mul,
        FreeMonoid.toList_ofList, spinWordHaar_reverse_append_tupleToWord]
    rw [Complex.le_def, Complex.zero_re, Complex.zero_im, hval]
    refine ⟨re_sum_spinHaarKernel_append_nonneg Q M α, ?_⟩
    rw [← hval]
    exact him.symm

private theorem spinHaarFunctional_apply {N : ℕ} (Q : SpinPlanarSubalgebra N)
    (f : TauCeti.StarPolynomial ℂ (Fin N × Fin N)) :
    spinHaarFunctional Q f = spinMonoidLinear Q (wordAlgHom N f) :=
  rfl

private theorem spinHaarFunctional_one {N : ℕ} (Q : SpinPlanarSubalgebra N) :
    spinHaarFunctional Q 1 = 1 := by
  rw [spinHaarFunctional_apply, map_one]
  change spinMonoidLinear Q (MonoidAlgebra.single 1 1) = 1
  rw [spinMonoidLinear_single, one_mul, FreeMonoid.toList_one, spinWordHaar_nil]

private theorem spinHaarFunctional_mul_comm {N : ℕ} (Q : SpinPlanarSubalgebra N)
    (f g : TauCeti.StarPolynomial ℂ (Fin N × Fin N)) :
    spinHaarFunctional Q (f * g) = spinHaarFunctional Q (g * f) := by
  rw [spinHaarFunctional_apply, spinHaarFunctional_apply, map_mul (wordAlgHom N),
    map_mul (wordAlgHom N), spinMonoidLinear_mul_comm]

end StarPolynomialHaarFunctional

section GNSBoundedMagicAndFixedPoints

private theorem spinHaarFunctional_continuous_leftMul {N : ℕ} (Q : SpinPlanarSubalgebra N)
    (f : TauCeti.StarPolynomial ℂ (Fin N × Fin N)) :
    Continuous ((spinHaarFunctional Q).leftMul f) := by
  refine (spinHaarFunctional Q).continuous_leftMul_of_adjoin_eq_top
    TauCeti.StarPolynomial.adjoin_range_X ?_ f
  rintro _ ⟨⟨a₀, b₀⟩, rfl⟩
  rw [(spinHaarFunctional Q).continuous_leftMul_iff]
  refine ⟨1, zero_le_one, fun d ↦ ?_⟩
  simp only [Complex.ofReal_one, one_pow, one_mul]
  have hsum_eq :
      (∑ b : Fin N,
        spinHaarFunctional Q
          (star (TauCeti.StarPolynomial.X (a₀, b) * d) *
            (TauCeti.StarPolynomial.X (a₀, b) * d))) =
        spinHaarFunctional Q (star d * d) := by
    have hterm : ∀ b : Fin N,
        spinHaarFunctional Q
          (star (TauCeti.StarPolynomial.X (a₀, b) * d) *
            (TauCeti.StarPolynomial.X (a₀, b) * d)) =
          spinMonoidLinear Q
            (wordAlgHom N (d * star d) *
              MonoidAlgebra.single (FreeMonoid.of (a₀, b)) 1) := by
      intro b
      have hmul : star (TauCeti.StarPolynomial.X (R := ℂ) (a₀, b) * d) *
          (TauCeti.StarPolynomial.X (a₀, b) * d) =
          ((star d * star (TauCeti.StarPolynomial.X (a₀, b))) *
            TauCeti.StarPolynomial.X (a₀, b)) * d := by
        simp [star_mul, mul_assoc]
      have htr : spinHaarFunctional Q
          (((star d * star (TauCeti.StarPolynomial.X (a₀, b))) *
            TauCeti.StarPolynomial.X (a₀, b)) * d) =
          spinHaarFunctional Q
            ((d * star d) *
              (star (TauCeti.StarPolynomial.X (a₀, b)) *
                TauCeti.StarPolynomial.X (a₀, b))) := by
        rw [spinHaarFunctional_mul_comm]
        simp [mul_assoc]
      rw [hmul, htr, spinHaarFunctional_apply,
        map_mul (wordAlgHom N) (d * star d),
        map_mul (wordAlgHom N) (star (TauCeti.StarPolynomial.X (a₀, b)))
          (TauCeti.StarPolynomial.X (a₀, b)),
        wordAlgHom_star_X, wordAlgHom_X, MonoidAlgebra.single_mul_single, one_mul]
      generalize wordAlgHom N (d * star d) = z
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp
      | add z₁ z₂ h₁ h₂ => rw [add_mul, add_mul, map_add, map_add, h₁, h₂]
      | single w c =>
        rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_one,
          spinMonoidLinear_single, spinMonoidLinear_single, FreeMonoid.toList_mul,
          FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_of,
          List.singleton_append, spinWordHaar_append_two_right, ite_true_of rfl]
    simp_rw [hterm]
    rw [← map_sum, ← Finset.mul_sum]
    have hmon : ∀ z : MonoidAlgebra ℂ (FreeMonoid (Fin N × Fin N)),
        spinMonoidLinear Q
          (z * ∑ b : Fin N, MonoidAlgebra.single (FreeMonoid.of (a₀, b)) 1) =
          spinMonoidLinear Q z := by
      intro z
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp
      | add z₁ z₂ h₁ h₂ => rw [add_mul, map_add, map_add, h₁, h₂]
      | single w c =>
        rw [Finset.mul_sum, map_sum]
        simp_rw [MonoidAlgebra.single_mul_single, mul_one, spinMonoidLinear_single,
          FreeMonoid.toList_mul, FreeMonoid.toList_of, ← Finset.mul_sum,
          sum_spinWordHaar_append_right]
    rw [hmon, ← spinHaarFunctional_apply, spinHaarFunctional_mul_comm]
  rw [← hsum_eq]
  have hrew : star d * star (TauCeti.StarPolynomial.X (a₀, b₀)) *
      TauCeti.StarPolynomial.X (a₀, b₀) * d =
      star (TauCeti.StarPolynomial.X (a₀, b₀) * d) *
        (TauCeti.StarPolynomial.X (a₀, b₀) * d) := by
    simp [star_mul, mul_assoc]
  rw [hrew]
  exact Finset.single_le_sum
    (fun b _ ↦ (spinHaarFunctional Q).square_nonneg (TauCeti.StarPolynomial.X (a₀, b) * d))
    (Finset.mem_univ b₀)

private noncomputable def spinGNSRep {N : ℕ} (Q : SpinPlanarSubalgebra N) :
    TauCeti.StarPolynomial ℂ (Fin N × Fin N) →⋆ₐ[ℂ]
      ((spinHaarFunctional Q).HilbertGNS →L[ℂ] (spinHaarFunctional Q).HilbertGNS) :=
  (spinHaarFunctional Q).boundedRepresentation (spinHaarFunctional_continuous_leftMul Q)

private theorem spinGNSRep_eq_zero_of_word_mul {N : ℕ} (Q : SpinPlanarSubalgebra N)
    {z : TauCeti.StarPolynomial ℂ (Fin N × Fin N)}
    (hz : ∀ w : FreeMonoid (Fin N × Fin N),
      spinMonoidLinear Q
        (MonoidAlgebra.single w 1 * wordAlgHom N (star z * z)) = 0) :
    spinGNSRep Q z = 0 := by
  refine (spinHaarFunctional Q).hilbertClassMap_clm_ext fun d ↦ ?_
  rw [spinGNSRep, TauCeti.StarPositiveFunctional.boundedRepresentation_hilbertClassMap,
    zero_apply, TauCeti.StarPositiveFunctional.hilbertClassMap_eq_zero_iff]
  have htr : spinHaarFunctional Q (star (z * d) * (z * d)) =
      spinHaarFunctional Q ((d * star d) * (star z * z)) := by
    have h1 : star (z * d) * (z * d) = (star d * (star z * z)) * d := by
      simp [star_mul, mul_assoc]
    rw [h1, spinHaarFunctional_mul_comm, mul_assoc]
  rw [htr, spinHaarFunctional_apply, map_mul]
  generalize wordAlgHom N (d * star d) = u
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => rw [add_mul, map_add, h₁, h₂, add_zero]
  | single w c =>
    have hsc : MonoidAlgebra.single w c = c • MonoidAlgebra.single w (1 : ℂ) := by
      simp
    rw [hsc, smul_mul_assoc, map_smul, hz w, smul_zero]

private noncomputable def spinGNSMagic {N : ℕ} (Q : SpinPlanarSubalgebra N) :
    Matrix (Fin N) (Fin N)
      ((spinHaarFunctional Q).HilbertGNS →L[ℂ] (spinHaarFunctional Q).HilbertGNS) :=
  Matrix.of fun a b ↦ spinGNSRep Q (TauCeti.StarPolynomial.X (a, b))

private theorem isMagicUnitary_spinGNSMagic {N : ℕ} (Q : SpinPlanarSubalgebra N) :
    (spinGNSMagic Q).IsMagicUnitary where
  isStarProjection_entry a b := by
    dsimp only [spinGNSMagic, Matrix.of_apply]
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, ← map_mul, ← sub_eq_zero, ← map_sub]
      refine spinGNSRep_eq_zero_of_word_mul Q fun w ↦ ?_
      simp only [star_sub, star_mul, map_sub, map_mul, wordAlgHom_X, wordAlgHom_star_X,
        sub_mul, mul_sub]
      simp only [MonoidAlgebra.single_mul_single, one_mul, spinMonoidLinear_single,
        FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append, List.nil_append]
      have h2 : spinWordHaar Q (w.toList ++ [(a, b), (a, b)]) =
          spinWordHaar Q (w.toList ++ [(a, b)]) := by
        rw [spinWordHaar_append_two_right, ite_true_of rfl]
      have h3 : spinWordHaar Q (w.toList ++ [(a, b), (a, b), (a, b)]) =
          spinWordHaar Q (w.toList ++ [(a, b)]) := by
        have ha : w.toList ++ [(a, b), (a, b), (a, b)] =
            (w.toList ++ [(a, b)]) ++ [(a, b), (a, b)] := by simp
        have hstep : spinWordHaar Q ((w.toList ++ [(a, b)]) ++ [(a, b), (a, b)]) =
            spinWordHaar Q ((w.toList ++ [(a, b)]) ++ [(a, b)]) := by
          rw [spinWordHaar_append_two_right, ite_true_of rfl]
        have hb : (w.toList ++ [(a, b)]) ++ [(a, b)] = w.toList ++ [(a, b), (a, b)] := by simp
        rw [ha, hstep, hb, h2]
      have h4 : spinWordHaar Q (w.toList ++ [(a, b), (a, b), (a, b), (a, b)]) =
          spinWordHaar Q (w.toList ++ [(a, b)]) := by
        have ha : w.toList ++ [(a, b), (a, b), (a, b), (a, b)] =
            (w.toList ++ [(a, b), (a, b)]) ++ [(a, b), (a, b)] := by simp
        have hstep : spinWordHaar Q ((w.toList ++ [(a, b), (a, b)]) ++ [(a, b), (a, b)]) =
            spinWordHaar Q ((w.toList ++ [(a, b), (a, b)]) ++ [(a, b)]) := by
          rw [spinWordHaar_append_two_right, ite_true_of rfl]
        have hb : (w.toList ++ [(a, b), (a, b)]) ++ [(a, b)] =
            w.toList ++ [(a, b), (a, b), (a, b)] := by simp
        rw [ha, hstep, hb, h3]
      rw [h4, h3, h2]
      ring
    · rw [IsSelfAdjoint, ← map_star, ← sub_eq_zero, ← map_sub]
      refine spinGNSRep_eq_zero_of_word_mul Q fun w ↦ ?_
      simp [wordAlgHom_X, wordAlgHom_star_X]
  row_sum a := by
    dsimp only [spinGNSMagic, Matrix.of_apply]
    rw [← map_sum, ← sub_eq_zero, ← map_one (spinGNSRep Q), ← map_sub]
    refine spinGNSRep_eq_zero_of_word_mul Q fun w ↦ ?_
    simp only [star_sub, star_sum, star_one, map_sub, map_mul, map_sum, map_one,
      wordAlgHom_X, wordAlgHom_star_X, sub_mul, mul_sub, mul_one, one_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul, map_sum,
      spinMonoidLinear_single, one_mul, FreeMonoid.toList_mul, FreeMonoid.toList_of]
    have h1 : (∑ b : Fin N, ∑ c : Fin N,
        spinWordHaar Q (w.toList ++ ([(a, b)] ++ [(a, c)]))) = spinWordHaar Q w.toList := by
      have hstep : ∀ b : Fin N,
          (∑ c : Fin N, spinWordHaar Q (w.toList ++ ([(a, b)] ++ [(a, c)]))) =
            spinWordHaar Q (w.toList ++ [(a, b)]) := by
        intro b
        rw [Fintype.sum_eq_single b]
        · simp [spinWordHaar_append_two_right]
        · intro c hc
          simp [spinWordHaar_append_two_right, hc.symm]
      simp_rw [hstep]
      exact sum_spinWordHaar_append_right Q w.toList a
    have h2 : (∑ b : Fin N, spinWordHaar Q (w.toList ++ [(a, b)])) =
        spinWordHaar Q w.toList :=
      sum_spinWordHaar_append_right Q w.toList a
    rw [h1, h2]
    ring
  col_sum b := by
    dsimp only [spinGNSMagic, Matrix.of_apply]
    rw [← map_sum, ← sub_eq_zero, ← map_one (spinGNSRep Q), ← map_sub]
    refine spinGNSRep_eq_zero_of_word_mul Q fun w ↦ ?_
    simp only [star_sub, star_sum, star_one, map_sub, map_mul, map_sum, map_one,
      wordAlgHom_X, wordAlgHom_star_X, sub_mul, mul_sub, mul_one, one_mul]
    simp_rw [Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul, map_sum,
      spinMonoidLinear_single, one_mul, FreeMonoid.toList_mul, FreeMonoid.toList_of]
    have h1 : (∑ a : Fin N, ∑ c : Fin N,
        spinWordHaar Q (w.toList ++ ([(a, b)] ++ [(c, b)]))) = spinWordHaar Q w.toList := by
      have hstep : ∀ a : Fin N,
          (∑ c : Fin N, spinWordHaar Q (w.toList ++ ([(a, b)] ++ [(c, b)]))) =
            spinWordHaar Q (w.toList ++ [(a, b)]) := by
        intro a
        rw [Fintype.sum_eq_single a]
        · simp [spinWordHaar_append_two_left]
        · intro c hc
          simp [spinWordHaar_append_two_left, hc.symm]
      simp_rw [hstep]
      exact sum_spinWordHaar_append_left Q w.toList b
    have h2 : (∑ a : Fin N, spinWordHaar Q (w.toList ++ [(a, b)])) =
        spinWordHaar Q w.toList :=
      sum_spinWordHaar_append_left Q w.toList b
    rw [h1, h2]
    ring
  row_ortho a b c hbc := by
    dsimp only [spinGNSMagic, Matrix.of_apply]
    rw [← map_mul]
    refine spinGNSRep_eq_zero_of_word_mul Q fun w ↦ ?_
    simp only [star_mul, map_mul, wordAlgHom_X, wordAlgHom_star_X,
      MonoidAlgebra.single_mul_single, one_mul, spinMonoidLinear_single, FreeMonoid.toList_mul,
      FreeMonoid.toList_of]
    have ha : w.toList ++ (([(a, c)] ++ [(a, b)]) ++ ([(a, b)] ++ [(a, c)])) =
        (w.toList ++ [(a, c), (a, b)]) ++ [(a, b), (a, c)] := by simp
    rw [ha, spinWordHaar_append_two_right, ite_false_of hbc]
  col_ortho a c b hac := by
    dsimp only [spinGNSMagic, Matrix.of_apply]
    rw [← map_mul]
    refine spinGNSRep_eq_zero_of_word_mul Q fun w ↦ ?_
    simp only [star_mul, map_mul, wordAlgHom_X, wordAlgHom_star_X,
      MonoidAlgebra.single_mul_single, one_mul, spinMonoidLinear_single, FreeMonoid.toList_mul,
      FreeMonoid.toList_of]
    have ha : w.toList ++ (([(c, b)] ++ [(a, b)]) ++ ([(a, b)] ++ [(c, b)])) =
        (w.toList ++ [(c, b), (a, b)]) ++ [(a, b), (c, b)] := by simp
    rw [ha, spinWordHaar_append_two_left, ite_false_of hac]

private noncomputable def polyWord {N k : ℕ} (j i : Fin k → Fin N) :
    TauCeti.StarPolynomial ℂ (Fin N × Fin N) :=
  (List.ofFn fun r : Fin k ↦ TauCeti.StarPolynomial.X (j r, i r)).prod

private theorem wordAlgHom_polyWord {N : ℕ} :
    ∀ {k : ℕ} (j i : Fin k → Fin N),
      wordAlgHom N (polyWord j i) = MonoidAlgebra.single (tupleToWord j i) 1
  | 0, j, i => by
    simp [polyWord, tupleToWord]
    rfl
  | m + 1, j, i => by
    rw [polyWord, List.ofFn_succ, List.prod_cons, map_mul, wordAlgHom_X]
    have htail : (List.ofFn fun r : Fin m ↦ TauCeti.StarPolynomial.X (R := ℂ)
        (j r.succ, i r.succ)).prod = polyWord (Fin.tail j) (Fin.tail i) := rfl
    rw [htail, wordAlgHom_polyWord, MonoidAlgebra.single_mul_single, one_mul]
    congr 1
    simp [tupleToWord, List.ofFn_succ, Fin.tail]

private theorem spinGNSRep_polyWord {N : ℕ} (Q : SpinPlanarSubalgebra N) :
    ∀ {k : ℕ} (j i : Fin k → Fin N),
      spinGNSRep Q (polyWord j i) =
        (List.ofFn fun r : Fin k ↦ spinGNSMagic Q (j r) (i r)).prod
  | 0, _, _ => by simp [polyWord]
  | m + 1, j, i => by
    rw [polyWord, List.ofFn_succ, List.prod_cons, map_mul, List.ofFn_succ, List.prod_cons]
    congr 1
    exact spinGNSRep_polyWord Q (Fin.tail j) (Fin.tail i)

private theorem spinGNSMagic_fixedSpace_iff {N : ℕ} (Q : SpinPlanarSubalgebra N)
    (k : ℕ) (x : SpinBox N k) :
    (∀ j : Fin k → Fin N,
      (∑ i : Fin k → Fin N,
        algebraMap ℂ ((spinHaarFunctional Q).HilbertGNS →L[ℂ] (spinHaarFunctional Q).HilbertGNS)
          (x i) *
          (List.ofFn fun r : Fin k ↦ spinGNSMagic Q (j r) (i r)).prod) =
        algebraMap ℂ _ (x j)) ↔
      x ∈ Q.space k := by
  constructor
  · intro hfix
    rw [← spinProj_eq_self_iff Q k x]
    ext j
    have hj := congrArg (spinHaarFunctional Q).hilbertPositiveLinearMap (hfix j)
    simp only [map_sum, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMapClass.map_smul, smul_eq_mul,
      TauCeti.StarPositiveFunctional.hilbertPositiveLinearMap_one, spinHaarFunctional_one,
      mul_one, ← spinGNSRep_polyWord] at hj
    have hval : ∀ i : Fin k → Fin N,
        (spinHaarFunctional Q).hilbertPositiveLinearMap (spinGNSRep Q (polyWord j i)) =
          spinHaarKernel Q k j i := by
      intro i
      rw [spinGNSRep,
        TauCeti.StarPositiveFunctional.hilbertPositiveLinearMap_boundedRepresentation,
        spinHaarFunctional_apply, wordAlgHom_polyWord, spinMonoidLinear_single, one_mul,
        spinWordHaar]
      refine spinHaarKernel_congr Q (by simp [tupleToWord]) (fun r ↦ ?_) (fun r ↦ ?_)
      · simp only [leftWordTuple, tupleToWord, FreeMonoid.toList_ofList, List.getElem_ofFn]
        rfl
      · simp only [rightWordTuple, tupleToWord, FreeMonoid.toList_ofList, List.getElem_ofFn]
        rfl
    simp_rw [hval, spinHaarKernel_def] at hj
    have hsum_x : x = ∑ i : Fin k → Fin N, x i • spinDelta N k i := by
      ext l
      rw [Finset.sum_apply, Fintype.sum_eq_single l]
      · simp [spinDelta_apply]
      · intro i hi
        simp [spinDelta_apply, hi.symm]
    conv_lhs => rw [hsum_x]
    rw [map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    exact hj
  · intro hx j
    simp_rw [← spinGNSRep_polyWord]
    let p : TauCeti.StarPolynomial ℂ (Fin N × Fin N) :=
      (∑ i : Fin k → Fin N,
        algebraMap ℂ (TauCeti.StarPolynomial ℂ (Fin N × Fin N)) (x i) * polyWord j i) -
        algebraMap ℂ (TauCeti.StarPolynomial ℂ (Fin N × Fin N)) (x j)
    have hrep_eq : (∑ i : Fin k → Fin N,
        algebraMap ℂ ((spinHaarFunctional Q).HilbertGNS →L[ℂ] (spinHaarFunctional Q).HilbertGNS)
          (x i) * spinGNSRep Q (polyWord j i)) -
        algebraMap ℂ
          ((spinHaarFunctional Q).HilbertGNS →L[ℂ] (spinHaarFunctional Q).HilbertGNS) (x j) =
        spinGNSRep Q p := by
      dsimp only [p]
      rw [map_sub, map_sum, AlgHomClass.commutes (spinGNSRep Q)]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, AlgHomClass.commutes (spinGNSRep Q)]
    rw [← sub_eq_zero, hrep_eq]
    suffices hinner : ∀ f g : TauCeti.StarPolynomial ℂ (Fin N × Fin N),
        ⟪(spinHaarFunctional Q).hilbertClassMap f,
          (spinGNSRep Q p) ((spinHaarFunctional Q).hilbertClassMap g)⟫_ℂ = 0 by
      refine (spinHaarFunctional Q).hilbertClassMap_clm_ext fun g ↦ ?_
      rw [zero_apply]
      let v := (spinGNSRep Q p) ((spinHaarFunctional Q).hilbertClassMap g)
      have hclm : innerSL ℂ v = 0 :=
        (spinHaarFunctional Q).hilbertClassMap_clm_ext fun f ↦ by
          rw [innerSL_apply_apply, zero_apply, ← inner_conj_symm v, hinner f g, map_zero]
      have hv0 : v = 0 := by simpa using congrArg (fun L ↦ L v) hclm
      exact hv0
    intro f g
    rw [spinGNSRep, TauCeti.StarPositiveFunctional.boundedRepresentation_hilbertClassMap,
      TauCeti.StarPositiveFunctional.inner_hilbertClassMap]
    dsimp only [p]
    simp only [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, mul_smul_comm, one_mul, map_sub, map_sum, LinearMapClass.map_smul,
      smul_eq_mul]
    have htr1 : ∀ i : Fin k → Fin N,
        spinHaarFunctional Q (star f * (polyWord j i * g)) =
          spinMonoidLinear Q
            (wordAlgHom N (g * star f) * MonoidAlgebra.single (tupleToWord j i) 1) := by
      intro i
      have ha : star f * (polyWord j i * g) = (star f * polyWord j i) * g := by
        rw [← mul_assoc]
      rw [ha, spinHaarFunctional_mul_comm, ← mul_assoc, spinHaarFunctional_apply,
        map_mul (wordAlgHom N), wordAlgHom_polyWord]
    have htr2 : spinHaarFunctional Q (star f * g) =
        spinMonoidLinear Q (wordAlgHom N (g * star f)) := by
      rw [spinHaarFunctional_mul_comm, spinHaarFunctional_apply]
    simp_rw [htr1, htr2]
    rw [sub_eq_zero]
    generalize wordAlgHom N (g * star f) = z
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add z₁ z₂ h₁ h₂ =>
      simp_rw [add_mul, map_add, mul_add]
      rw [Finset.sum_add_distrib, h₁, h₂]
    | single w c =>
      simp_rw [MonoidAlgebra.single_mul_single, mul_one, spinMonoidLinear_single,
        ← mul_assoc (x _) c _, mul_comm (x _) c, mul_assoc c (x _) _, ← Finset.mul_sum]
      congr 1
      have hw_app : ∀ i : Fin k → Fin N,
          spinWordHaar Q (w * tupleToWord j i).toList =
            spinHaarKernel Q (w.toList.length + k)
              (Fin.append (leftWordTuple w.toList) j)
              (Fin.append (rightWordTuple w.toList) i) := by
        intro i
        rw [spinWordHaar, FreeMonoid.toList_mul]
        have hlen : (w.toList ++ (tupleToWord j i).toList).length = w.toList.length + k := by
          simp [tupleToWord]
        refine spinHaarKernel_congr Q hlen (fun r ↦ ?_) (fun r ↦ ?_)
        · have hr_lt : r.1 < w.toList.length + k := hlen ▸ r.2
          dsimp only [leftWordTuple, Fin.cast]
          by_cases hr : r.1 < w.toList.length
          · have hc : (⟨r.1, hr_lt⟩ : Fin (w.toList.length + k)) =
                Fin.castAdd k ⟨r.1, hr⟩ := Fin.ext rfl
            rw [hc, Fin.append_left, List.getElem_append_left hr]
            rfl
          · have hc : (⟨r.1, hr_lt⟩ : Fin (w.toList.length + k)) =
                Fin.natAdd w.toList.length ⟨r.1 - w.toList.length, by omega⟩ := by
              apply Fin.ext
              simp only [Fin.val_natAdd]
              omega
            rw [hc, Fin.append_right, List.getElem_append_right (Nat.le_of_not_lt hr)]
            simp [tupleToWord]
        · have hr_lt : r.1 < w.toList.length + k := hlen ▸ r.2
          dsimp only [rightWordTuple, Fin.cast]
          by_cases hr : r.1 < w.toList.length
          · have hc : (⟨r.1, hr_lt⟩ : Fin (w.toList.length + k)) =
                Fin.castAdd k ⟨r.1, hr⟩ := Fin.ext rfl
            rw [hc, Fin.append_left, List.getElem_append_left hr]
            rfl
          · have hc : (⟨r.1, hr_lt⟩ : Fin (w.toList.length + k)) =
                Fin.natAdd w.toList.length ⟨r.1 - w.toList.length, by omega⟩ := by
              apply Fin.ext
              simp only [Fin.val_natAdd]
              omega
            rw [hc, Fin.append_right, List.getElem_append_right (Nat.le_of_not_lt hr)]
            simp [tupleToWord]
      simp_rw [hw_app]
      exact sum_spinHaarKernel_append_of_mem Q hx
        (leftWordTuple w.toList) (rightWordTuple w.toList) j

end GNSBoundedMagicAndFixedPoints

section SeparableHilbertAmplification

/-- Applying any unital $*$-algebra homomorphism entrywise to a magic unitary produces a magic
unitary. -/
theorem isMagicUnitary_map_of_starAlgHom {n A B : Type*} [Fintype n]
    [Ring A] [StarRing A] [Algebra ℂ A] [Ring B] [StarRing B] [Algebra ℂ B]
    {u : Matrix n n A} (hu : u.IsMagicUnitary) (Ψ : A →⋆ₐ[ℂ] B) :
    (u.map Ψ).IsMagicUnitary where
  isStarProjection_entry i j := by
    simp only [Matrix.map_apply]
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, ← map_mul, (hu.isStarProjection_entry i j).isIdempotentElem.eq]
    · rw [IsSelfAdjoint, ← map_star, (hu.isStarProjection_entry i j).isSelfAdjoint.star_eq]
  row_sum i := by
    simp only [Matrix.map_apply, ← map_sum, hu.row_sum i, map_one]
  col_sum j := by
    simp only [Matrix.map_apply, ← map_sum, hu.col_sum j, map_one]
  row_ortho i j k hjk := by
    simp only [Matrix.map_apply, ← map_mul, hu.row_ortho i j k hjk, map_zero]
  col_ortho i k j hik := by
    simp only [Matrix.map_apply, ← map_mul, hu.col_ortho i k j hik, map_zero]

private theorem separableSpace_hilbertGNS {N : ℕ} (Q : SpinPlanarSubalgebra N) :
    TopologicalSpace.SeparableSpace (spinHaarFunctional Q).HilbertGNS := by
  let H₀ := (spinHaarFunctional Q).HilbertGNS
  let Letter := (Fin N × Fin N) × Bool
  let wVec : List Letter → H₀ := fun l ↦
    (spinHaarFunctional Q).hilbertClassMap
      ((l.map (TauCeti.StarPolynomial.withStar TauCeti.StarPolynomial.X)).prod)
  let combo : ∀ words : List (List Letter), (Fin words.length → ℂ) → H₀ :=
    fun words c ↦ ∑ r : Fin words.length, c r • wVec (words[r.1]'r.2)
  let U : Set H₀ := ⋃ words : List (List Letter), Set.range (combo words)
  have hU_sep : TopologicalSpace.IsSeparable U := by
    refine TopologicalSpace.IsSeparable.iUnion fun words ↦ ?_
    have hcont : Continuous (combo words) := by
      have hsum_cont : ∀ s : Finset (Fin words.length),
          Continuous (fun c : Fin words.length → ℂ ↦
            ∑ r ∈ s, c r • wVec (words[r.1]'r.2)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert r s hr ih =>
          simp_rw [Finset.sum_insert hr]
          exact ((continuous_apply r).smul continuous_const).add ih
      exact hsum_cont Finset.univ
    exact TopologicalSpace.isSeparable_range hcont
  have hrange_sub : Set.range (spinHaarFunctional Q).hilbertClassMap ⊆ U := by
    rintro _ ⟨f, rfl⟩
    have htop : f ∈ Submodule.span ℂ
        (Set.range fun l : List Letter ↦
          (l.map (TauCeti.StarPolynomial.withStar
            (TauCeti.StarPolynomial.X (R := ℂ)))).prod) := by
      rw [TauCeti.StarPolynomial.span_range_list_prod_withStar]
      trivial
    have hmap : (spinHaarFunctional Q).hilbertClassMap f ∈
        Submodule.span ℂ (Set.range wVec) := by
      have hm := Submodule.mem_map_of_mem htop
        (f := (spinHaarFunctional Q).hilbertClassMap)
      rwa [LinearMap.map_span, ← Set.range_comp] at hm
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmap
    · rintro _ ⟨l, rfl⟩
      refine Set.mem_iUnion.mpr ⟨[l], fun _ ↦ 1, ?_⟩
      dsimp only [combo]
      rw [Fintype.sum_eq_single ⟨0, by simp⟩]
      · simp
      · intro r hr
        have hr_lt : r.1 < 1 := by simp
        have hr0 : r = ⟨0, by simp⟩ := by
          apply Fin.ext
          dsimp only
          omega
        exact (hr hr0).elim
    · refine Set.mem_iUnion.mpr ⟨[], Fin.elim0, ?_⟩
      simp [combo]
    · rintro u₁ u₂ _ _ hu₁ hu₂
      rcases Set.mem_iUnion.mp hu₁ with ⟨w₁, c₁, rfl⟩
      rcases Set.mem_iUnion.mp hu₂ with ⟨w₂, c₂, rfl⟩
      let c₁₂ : Fin (w₁ ++ w₂).length → ℂ :=
        Fin.append c₁ c₂ ∘ Fin.cast (List.length_append)
      refine Set.mem_iUnion.mpr ⟨w₁ ++ w₂, c₁₂, ?_⟩
      dsimp only [combo, c₁₂, Function.comp_apply]
      let eqv : (Fin w₁.length ⊕ Fin w₂.length) ≃ Fin (w₁ ++ w₂).length :=
        finSumFinEquiv.trans (Fin.castOrderIso List.length_append.symm).toEquiv
      rw [← Fintype.sum_equiv eqv _ _ fun _ ↦ rfl, Fintype.sum_sum_type]
      congr 1
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hcast : Fin.cast List.length_append (eqv (Sum.inl r)) =
            Fin.castAdd w₂.length r := Fin.ext rfl
        rw [hcast, Fin.append_left]
        congr 2
        have hlt : (eqv (Sum.inl r)).1 < w₁.length := r.2
        exact List.getElem_append_left hlt
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hcast : Fin.cast List.length_append (eqv (Sum.inr s)) =
            Fin.natAdd w₁.length s := Fin.ext rfl
        rw [hcast, Fin.append_right]
        congr 2
        have hge : w₁.length ≤ (eqv (Sum.inr s)).1 := by
          change w₁.length ≤ w₁.length + s.1
          omega
        have heq_sub : (eqv (Sum.inr s)).1 - w₁.length = s.1 := by
          change (w₁.length + s.1) - w₁.length = s.1
          omega
        rw [List.getElem_append_right hge]
        simp [heq_sub]
    · rintro a u _ hu
      rcases Set.mem_iUnion.mp hu with ⟨w₁, c₁, rfl⟩
      refine Set.mem_iUnion.mpr ⟨w₁, fun r ↦ a * c₁ r, ?_⟩
      dsimp only [combo]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_smul]
  rcases hU_sep with ⟨D, hD_cnt, hU_sub⟩
  refine ⟨⟨D, hD_cnt, ?_⟩⟩
  have hdense_U : Dense U :=
    (spinHaarFunctional Q).denseRange_hilbertClassMap.mono hrange_sub
  intro v
  simpa only [closure_closure] using closure_mono hU_sub (hdense_U v)

private noncomputable def ampliationStarHom (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] :
    (H →L[ℂ] H) →⋆ₐ[ℂ] (lp (fun _ : ℕ ↦ H) 2 →L[ℂ] lp (fun _ : ℕ ↦ H) 2) where
  toFun T := lp.ampliation ℕ 2 T
  map_one' := lp.ampliation_one
  map_mul' := lp.ampliation_mul
  map_zero' := map_zero _
  map_add' := map_add _
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, lp.ampliation_one]
  map_star' T := (lp.star_ampliation T).symm

private noncomputable def conjUnitaryStarHom {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (U : E ≃ₗᵢ[ℂ] F) :
    (E →L[ℂ] E) →⋆ₐ[ℂ] (F →L[ℂ] F) where
  toFun T :=
    U.toLinearIsometry.toContinuousLinearMap ∘L T ∘L
      U.symm.toLinearIsometry.toContinuousLinearMap
  map_one' := by
    ext y
    simp
  map_mul' T S := by
    ext y
    simp
  map_zero' := by
    ext y
    simp
  map_add' T S := by
    ext y
    simp
  commutes' r := by
    ext y
    simp [Algebra.algebraMap_eq_smul_one]
  map_star' T := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    have h1 : ⟪U ((T†) (U.symm x)), y⟫_ℂ = ⟪(T†) (U.symm x), U.symm y⟫_ℂ := by
      conv_lhs => rw [← U.apply_symm_apply y]
      exact U.inner_map_map _ _
    have h2 : ⟪x, U (T (U.symm y))⟫_ℂ = ⟪U.symm x, T (U.symm y)⟫_ℂ := by
      conv_lhs => rw [← U.apply_symm_apply x]
      exact U.inner_map_map _ _
    rw [h1, h2, ContinuousLinearMap.adjoint_inner_left]

private theorem conjUnitaryStarHom_injective {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (U : E ≃ₗᵢ[ℂ] F) :
    Function.Injective (conjUnitaryStarHom U) := by
  intro T S h
  ext x
  have hx := congrArg (fun A : F →L[ℂ] F ↦ U.symm (A (U x))) h
  simpa [conjUnitaryStarHom] using hx

/-- **Self-contained $\ell^2(\mathbb{N})$ reconstruction for spin planar subalgebras**: for every
`Q : SpinPlanarSubalgebra N`, there exists a magic unitary `u` over
`lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2` whose degree-`k` tensor-power fixed space equals
`Q.space k` for every `k : ℕ`. -/
theorem exists_magicUnitary_l2_fixedSpace_eq {N : ℕ} (Q : SpinPlanarSubalgebra N) :
    ∃ (u : Matrix (Fin N) (Fin N) (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))
      (_ : u.IsMagicUnitary),
      ∀ (k : ℕ) (x : SpinBox N k),
        (∀ j : Fin k → Fin N,
          (∑ i : Fin k → Fin N,
            algebraMap ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (x i) *
              (List.ofFn fun r : Fin k ↦ u (j r) (i r)).prod) =
            algebraMap ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (x j)) ↔
          x ∈ Q.space k := by
  have hsep0 : TopologicalSpace.SeparableSpace (spinHaarFunctional Q).HilbertGNS :=
    separableSpace_hilbertGNS Q
  let H_inf := lp (fun _ : ℕ ↦ (spinHaarFunctional Q).HilbertGNS) 2
  have hsep_inf : TopologicalSpace.SeparableSpace H_inf := lp.separableSpace (by norm_num)
  have hnot_fin : ¬ FiniteDimensional ℂ H_inf := by
    intro hfin
    let Ω := (spinHaarFunctional Q).hilbertCyclicVector
    have hΩ_norm : ‖Ω‖ = 1 :=
      (spinHaarFunctional Q).norm_hilbertCyclicVector (spinHaarFunctional_one Q)
    let eVec : ℕ → H_inf := fun n ↦ lp.single 2 n Ω
    have horth : Orthonormal ℂ eVec := by
      refine ⟨fun n ↦ ?_, fun {m n} hmn ↦ ?_⟩
      · dsimp only [eVec]
        rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), hΩ_norm]
      · dsimp only [eVec]
        rw [lp.inner_eq_tsum]
        have h0 : ∀ l : ℕ,
            ⟪(lp.single 2 m Ω : H_inf) l, (lp.single 2 n Ω : H_inf) l⟫_ℂ = 0 := by
          intro l
          by_cases hlm : l = m
          · subst hlm
            simp [Pi.single_eq_of_ne hmn]
          · simp [Pi.single_eq_of_ne hlm]
        simp_rw [h0]
        exact tsum_zero
    exact Infinite.not_finite horth.linearIndependent.finite
  obtain ⟨U⟩ := TauCeti.nonempty_linearIsometryEquiv_lp_nat ℂ H_inf hnot_fin
  let Ψ : ((spinHaarFunctional Q).HilbertGNS →L[ℂ] (spinHaarFunctional Q).HilbertGNS) →⋆ₐ[ℂ]
      (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
    (conjUnitaryStarHom U).comp (ampliationStarHom (spinHaarFunctional Q).HilbertGNS)
  have hΨ_inj : Function.Injective Ψ :=
    (conjUnitaryStarHom_injective U).comp fun _ _ h ↦ lp.ampliation_injective h
  let u := (spinGNSMagic Q).map Ψ
  refine ⟨u, isMagicUnitary_map_of_starAlgHom (isMagicUnitary_spinGNSMagic Q) Ψ, fun k x ↦ ?_⟩
  rw [← spinGNSMagic_fixedSpace_iff Q k x]
  refine forall_congr' fun j ↦ ?_
  have hprod : ∀ i : Fin k → Fin N,
      (List.ofFn fun r : Fin k ↦ u (j r) (i r)).prod =
        Ψ ((List.ofFn fun r : Fin k ↦ spinGNSMagic Q (j r) (i r)).prod) := by
    intro i
    have hmap_list : (List.ofFn fun r : Fin k ↦ u (j r) (i r)) =
        (List.ofFn fun r : Fin k ↦ spinGNSMagic Q (j r) (i r)).map Ψ := by
      rw [List.map_ofFn]
      rfl
    rw [hmap_list, ← map_list_prod]
  have hlhs : (∑ i : Fin k → Fin N,
      algebraMap ℂ (lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (x i) *
        (List.ofFn fun r : Fin k ↦ u (j r) (i r)).prod) =
      Ψ (∑ i : Fin k → Fin N,
        algebraMap ℂ
          ((spinHaarFunctional Q).HilbertGNS →L[ℂ] (spinHaarFunctional Q).HilbertGNS)
          (x i) *
          (List.ofFn fun r : Fin k ↦ spinGNSMagic Q (j r) (i r)).prod) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, AlgHomClass.commutes Ψ, hprod i]
  rw [hlhs, ← AlgHomClass.commutes Ψ (x j)]
  exact hΨ_inj.eq_iff

end SeparableHilbertAmplification

end PlanarAlgebra
