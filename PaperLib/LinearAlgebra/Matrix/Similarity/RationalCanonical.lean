module

public import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
public import PaperLib.LinearAlgebra.Matrix.Similarity.Basic

import PaperLib.LinearAlgebra.Charpoly.Cyclic
import Mathlib.Algebra.Module.PID
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Rational Canonical Form, Fillmore's Theorem over Fields, and Integral Monic Descent

This module develops the invariant-factor rational canonical form for square matrices over fields,
Fillmore's prescribed-diagonal similarity theorem over fields, and Gauss-lemma monic divisor
descent to rational canonical forms over fraction fields of integrally closed domains.

## Main declarations

- `PaperLib.Matrix.blockCompanion`: block-diagonal Frobenius companion matrix of a tuple of
  polynomials `d : Fin r → R[X]` of block sizes `m : Fin r → ℕ` summing to `n`, reindexed to
  `Fin n` along `finSigmaFinEquiv.trans (finCongr hsum)`.
- `PaperLib.Matrix.blockCompanion_def`, `PaperLib.Matrix.blockCompanion_map`,
  `PaperLib.Matrix.charpoly_blockCompanion`,
  `PaperLib.Matrix.exists_offDiag_eq_one_blockCompanion`,
  `PaperLib.Matrix.aeval_blockCompanion_eq_zero_iff`: definitional unfolding, ring-homomorphism
  functoriality, characteristic polynomial product formula, off-diagonal unit existence when some
  block has size at least `2`, and polynomial annihilator characterization.
- `PaperLib.Matrix.exists_isSimilar_blockCompanion`: invariant-factor rational canonical form over
  a field `K`, decomposing any `A : Matrix (Fin n) (Fin n) K` up to `GL (Fin n) K`-similarity into
  a block companion matrix of monic polynomials `d₀ ∣ d₁ ∣ ⋯ ∣ d_{r-1}` of positive degrees
  summing to `n` whose product is `A.charpoly`.
- `PaperLib.Matrix.exists_diag_eq_and_isSimilar_of_notMem_range_scalar`: Fillmore's theorem over
  fields, realizing any prescribed diagonal `γ : Fin n → K` with `∑ i, γ i = A.trace` in the
  similarity class of any non-scalar matrix `A`.
- `PaperLib.Polynomial.existsUnique_monic_map_eq_of_dvd_map`,
  `PaperLib.Matrix.exists_isSimilar_map_blockCompanion_of_isIntegrallyClosed`,
  `PaperLib.Matrix.exists_offDiag_eq_one_and_isSimilar_map_of_isIntegrallyClosed`: monic divisor
  descent from `K[X]` to `R[X]` over an integrally closed domain `R` with fraction field `K`,
  integral rational canonical form over `K`, and existence of an integral representative with an
  off-diagonal `1` in the `GL (Fin n) K`-similarity class of any non-scalar matrix over `R`.
- `PaperLib.Matrix.exists_diag_finTwo_rat_benchmark`,
  `PaperLib.Matrix.exists_diag_finThree_rat_nilpotent`,
  `PaperLib.Matrix.exists_offDiag_eq_one_finTwo_int_map_rat`: concrete `Fin 2` and `Fin 3` rational
  and integer benchmarks.
-/

public section

open Polynomial
open scoped DirectSum

/-! ### Section 1: Block-Diagonal Frobenius Companion Matrices -/

namespace PaperLib.Matrix

open _root_.Matrix

section BlockCompanionRing

variable {R S : Type*} [Ring R] [Ring S]

/-- The `n × n` **block-diagonal Frobenius companion matrix** attached to block sizes
`m : Fin r → ℕ`, polynomials `d : Fin r → R[X]`, and size-sum witness `hsum : ∑ s, m s = n`,
formed by reindexing `Matrix.blockDiagonal' (fun s ↦ Matrix.companion (m s) (d s))` along
`finSigmaFinEquiv.trans (finCongr hsum) : (Σ s : Fin r, Fin (m s)) ≃ Fin n`. -/
def blockCompanion {r n : ℕ} (m : Fin r → ℕ) (d : Fin r → R[X])
    (hsum : ∑ s : Fin r, m s = n) : Matrix (Fin n) (Fin n) R :=
  (Matrix.blockDiagonal' fun s : Fin r ↦ Matrix.companion (m s) (d s)).reindex
    (finSigmaFinEquiv.trans (finCongr hsum)) (finSigmaFinEquiv.trans (finCongr hsum))

/-- Definitional unfolding of `PaperLib.Matrix.blockCompanion`. -/
theorem blockCompanion_def {r n : ℕ} (m : Fin r → ℕ) (d : Fin r → R[X])
    (hsum : ∑ s : Fin r, m s = n) :
    blockCompanion m d hsum =
      (Matrix.blockDiagonal' fun s : Fin r ↦ Matrix.companion (m s) (d s)).reindex
        (finSigmaFinEquiv.trans (finCongr hsum)) (finSigmaFinEquiv.trans (finCongr hsum)) := by
  rfl

/-- `PaperLib.Matrix.blockCompanion` commutes with applying any ring homomorphism `φ : R →+* S`
entrywise and coefficientwise. -/
theorem blockCompanion_map {r n : ℕ} (m : Fin r → ℕ) (d : Fin r → R[X])
    (hsum : ∑ s : Fin r, m s = n) (φ : R →+* S) :
    (blockCompanion m d hsum).map φ = blockCompanion m (fun s ↦ (d s).map φ) hsum := by
  have hsub :
      ((blockDiagonal' fun s : Fin r ↦ companion (m s) (d s)).submatrix
          (finSigmaFinEquiv.trans (finCongr hsum)).symm
          (finSigmaFinEquiv.trans (finCongr hsum)).symm).map φ =
        ((blockDiagonal' fun s : Fin r ↦ companion (m s) (d s)).map φ).submatrix
          (finSigmaFinEquiv.trans (finCongr hsum)).symm
          (finSigmaFinEquiv.trans (finCongr hsum)).symm :=
    rfl
  rw [blockCompanion_def, blockCompanion_def, reindex_apply, reindex_apply, hsub,
    blockDiagonal'_map _ φ (map_zero φ)]
  simp_rw [companion_map]

/-- If some block has size `2 ≤ m s`, then `PaperLib.Matrix.blockCompanion m d hsum` has at least
one off-diagonal entry equal to `1`. -/
theorem exists_offDiag_eq_one_blockCompanion {r n : ℕ} (m : Fin r → ℕ) (d : Fin r → R[X])
    (hsum : ∑ s : Fin r, m s = n) (h2 : ∃ s : Fin r, 2 ≤ m s) :
    ∃ i j : Fin n, i ≠ j ∧ blockCompanion m d hsum i j = 1 := by
  rcases h2 with ⟨s, hs⟩
  let e : (Σ t : Fin r, Fin (m t)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  let x : Σ t : Fin r, Fin (m t) := ⟨s, ⟨1, hs⟩⟩
  let y : Σ t : Fin r, Fin (m t) := ⟨s, ⟨0, Nat.lt_of_lt_of_le (by decide : 0 < 2) hs⟩⟩
  have hxy : x ≠ y := fun h ↦ by
    have h2' : (1 : ℕ) = 0 := congrArg (fun z : Σ t : Fin r, Fin (m t) ↦ z.2.1) h
    omega
  refine ⟨e x, e y, e.injective.ne hxy, ?_⟩
  change (blockDiagonal' fun t : Fin r ↦ companion (m t) (d t)) (e.symm (e x)) (e.symm (e y)) = 1
  rw [e.symm_apply_apply, e.symm_apply_apply, blockDiagonal'_apply_eq, companion_apply]
  have hlt : (0 : ℕ) + 1 < m s := hs
  simp [hlt]

end BlockCompanionRing

section BlockCompanionCommRing

variable {R : Type*} [CommRing R]

private lemma charmatrix_blockDiagonal' {r : ℕ} (m : Fin r → ℕ)
    (M : ∀ s : Fin r, Matrix (Fin (m s)) (Fin (m s)) R) :
    (blockDiagonal' M).charmatrix = blockDiagonal' fun s ↦ (M s).charmatrix := by
  ext ⟨s, i⟩ ⟨t, j⟩
  by_cases hst : s = t
  · subst hst
    by_cases hij : i = j
    · subst hij; simp
    · have hne : (⟨s, i⟩ : Σ u, Fin (m u)) ≠ ⟨s, j⟩ := fun h ↦
        hij (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      rw [charmatrix_apply_ne _ _ _ hne, blockDiagonal'_apply_eq, blockDiagonal'_apply_eq,
        charmatrix_apply_ne _ _ _ hij]
  · have hne : (⟨s, i⟩ : Σ u, Fin (m u)) ≠ ⟨t, j⟩ := fun h ↦ hst (congrArg Sigma.fst h)
    rw [charmatrix_apply_ne _ _ _ hne, blockDiagonal'_apply_ne _ _ _ hst,
      blockDiagonal'_apply_ne _ _ _ hst, map_zero, neg_zero]

/-- Over a commutative ring `R`, if each `d s` is monic of `natDegree` equal to `m s`, then the
characteristic polynomial of `PaperLib.Matrix.blockCompanion m d hsum` is the product `∏ s, d s`.
-/
theorem charpoly_blockCompanion {r n : ℕ} {m : Fin r → ℕ} {d : Fin r → R[X]}
    (hsum : ∑ s : Fin r, m s = n) (hmonic : ∀ s : Fin r, (d s).Monic)
    (hdeg : ∀ s : Fin r, (d s).natDegree = m s) :
    (blockCompanion m d hsum).charpoly = ∏ s : Fin r, d s := by
  rw [blockCompanion_def, charpoly_reindex, charpoly, charmatrix_blockDiagonal', det_blockDiagonal']
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  change (companion (m s) (d s)).charpoly = d s
  exact charpoly_companion_of_coeff
    (by rw [← hdeg s, coeff_natDegree, (hmonic s).leadingCoeff])
    (degree_le_of_natDegree_le (hdeg s).le)

/-- `Matrix.blockDiagonal'` packaged as an `R`-algebra homomorphism out of the product of matrix
algebras. -/
private def blockDiagonal'AlgHom {r : ℕ} (m : Fin r → ℕ) :
    (∀ s : Fin r, Matrix (Fin (m s)) (Fin (m s)) R) →ₐ[R]
      Matrix (Σ s : Fin r, Fin (m s)) (Σ s : Fin r, Fin (m s)) R where
  toRingHom := blockDiagonal'RingHom (fun s : Fin r ↦ Fin (m s)) R
  commutes' c := by
    change blockDiagonal' (fun s : Fin r ↦ algebraMap R (Matrix (Fin (m s)) (Fin (m s)) R) c) =
      algebraMap R (Matrix (Σ s : Fin r, Fin (m s)) (Σ s : Fin r, Fin (m s)) R) c
    simp_rw [Matrix.algebraMap_eq_diagonal]
    exact blockDiagonal'_diagonal fun _ _ ↦ c

/-- Over a nontrivial commutative ring `R`, when every block polynomial `d s` is monic of positive
`natDegree` `m s`, a polynomial `q ∈ R[X]` annihilates `PaperLib.Matrix.blockCompanion m d hsum` if
and only if `d s ∣ q` for every block index `s`. -/
theorem aeval_blockCompanion_eq_zero_iff [Nontrivial R] {r n : ℕ} {m : Fin r → ℕ}
    {d : Fin r → R[X]} (hsum : ∑ s : Fin r, m s = n) (hmonic : ∀ s : Fin r, (d s).Monic)
    (hm_pos : ∀ s : Fin r, 1 ≤ m s) (hdeg : ∀ s : Fin r, (d s).natDegree = m s) (q : R[X]) :
    Polynomial.aeval (blockCompanion m d hsum) q = 0 ↔ ∀ s : Fin r, d s ∣ q := by
  let e := finSigmaFinEquiv.trans (finCongr hsum)
  let Φ := reindexAlgEquiv R R e
  have hΦ : blockCompanion m d hsum =
      Φ (blockDiagonal'AlgHom m fun s ↦ companion (m s) (d s)) := rfl
  rw [hΦ]
  have haeval : Polynomial.aeval (Φ (blockDiagonal'AlgHom m fun s ↦ companion (m s) (d s))) q =
      Φ (blockDiagonal'AlgHom m fun s ↦ Polynomial.aeval (companion (m s) (d s)) q) := by
    calc
      Polynomial.aeval (Φ (blockDiagonal'AlgHom m fun s ↦ companion (m s) (d s))) q
        = Φ (Polynomial.aeval (blockDiagonal'AlgHom m fun s ↦ companion (m s) (d s)) q) := by
            simpa using Polynomial.aeval_algHom_apply Φ.toAlgHom _ q
      _ = Φ (blockDiagonal'AlgHom m
            (Polynomial.aeval (fun s : Fin r ↦ companion (m s) (d s)) q)) := by
            congr 1; simpa using Polynomial.aeval_algHom_apply (blockDiagonal'AlgHom m) _ q
      _ = Φ (blockDiagonal'AlgHom m fun s ↦ Polynomial.aeval (companion (m s) (d s)) q) := by
            congr 2; ext s : 1
            exact (Polynomial.aeval_algHom_apply
              (Pi.evalAlgHom R (fun t : Fin r ↦ Matrix (Fin (m t)) (Fin (m t)) R) s)
              (fun t : Fin r ↦ companion (m t) (d t)) q).symm
  rw [haeval, map_eq_zero_iff Φ Φ.injective]
  have hinj : Function.Injective (blockDiagonal'AlgHom (R := R) m) := fun M N hMN ↦ by
    ext s i j; simpa [blockDiagonal'AlgHom] using congrFun (congrFun hMN ⟨s, i⟩) ⟨s, j⟩
  rw [map_eq_zero_iff (blockDiagonal'AlgHom m) hinj, funext_iff]
  refine forall_congr' fun s ↦ ?_
  rw [Pi.zero_apply]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp (hm_pos s))
  have hk_deg : (d s).degree = (k + 1 : ℕ) := by
    rw [degree_eq_natDegree (hmonic s).ne_zero, hdeg s, hk]
  rw [hk]
  exact aeval_companion_eq_zero_iff_dvd (hmonic s) hk_deg q

end BlockCompanionCommRing

/-! ### Section 2: Invariant-Factor Rational Canonical Form over Fields -/

section RationalCanonicalField

/-- Data packaging a single prime-power summand `p ^ e` with `p` monic irreducible in `K[X]` and
`1 ≤ e`. -/
private structure PrimePowerFactor (K : Type*) [Field K] where
  base : K[X]
  exp : ℕ
  monic_base : base.Monic
  irreducible_base : Irreducible base
  one_le_exp : 1 ≤ exp

/-- Direct-product module of quotients attached to a list of polynomials `L : List K[X]`. -/
private abbrev listQuotMod (K : Type*) [Field K] (L : List K[X]) : Type _ :=
  ∀ i : Fin L.length, K[X] ⧸ Ideal.span {L.get i}

variable {K : Type*} [Field K]

private noncomputable def PrimePowerFactor.poly (f : PrimePowerFactor K) : K[X] :=
  f.base ^ f.exp

private lemma PrimePowerFactor.monic_poly (f : PrimePowerFactor K) : f.poly.Monic :=
  f.monic_base.pow f.exp

private lemma PrimePowerFactor.one_le_natDegree (f : PrimePowerFactor K) :
    1 ≤ f.poly.natDegree := by
  rw [PrimePowerFactor.poly, f.monic_base.natDegree_pow]
  exact Nat.mul_le_mul f.one_le_exp f.irreducible_base.natDegree_pos

private lemma isCoprime_poly_of_base_ne {f g : PrimePowerFactor K} (hne : f.base ≠ g.base) :
    IsCoprime f.poly g.poly := by
  have hnot_assoc : ¬ Associated f.base g.base := fun hassoc ↦
    hne (eq_of_monic_of_associated f.monic_base g.monic_base hassoc)
  exact ((Irreducible.coprime_iff_not_dvd f.irreducible_base).mpr fun hdvd ↦
    hnot_assoc (f.irreducible_base.associated_of_dvd g.irreducible_base hdvd)).pow

private lemma isCoprime_list_prod_right {p : K[X]} :
    ∀ {L : List K[X]}, (∀ q ∈ L, IsCoprime p q) → IsCoprime p L.prod
  | [], _ => isCoprime_one_right
  | q :: L, h => by
    rw [List.prod_cons]
    exact (h q List.mem_cons_self).mul_right
      (isCoprime_list_prod_right fun r hr ↦ h r (List.mem_cons_of_mem q hr))

private lemma monic_list_prod_of_monic :
    ∀ {L : List K[X]}, (∀ p ∈ L, p.Monic) → L.prod.Monic
  | [], _ => monic_one
  | p :: L, h => by
    rw [List.prod_cons]
    exact (h p List.mem_cons_self).mul
      (monic_list_prod_of_monic fun q hq ↦ h q (List.mem_cons_of_mem p hq))

/-- Chinese Remainder Theorem as a `K[X]`-linear equivalence
`(K[X] ⧸ Ideal.span {f * g}) ≃ₗ[K[X]] (K[X] ⧸ Ideal.span {f}) × (K[X] ⧸ Ideal.span {g})`
for coprime polynomials `f, g : K[X]`. -/
private noncomputable def quotSpanMulLinearEquivProd {f g : K[X]} (hcop : IsCoprime f g) :
    (K[X] ⧸ Ideal.span {f * g}) ≃ₗ[K[X]]
      (K[X] ⧸ Ideal.span {f}) × (K[X] ⧸ Ideal.span {g}) := by
  have hcopI : IsCoprime (Ideal.span ({f} : Set K[X])) (Ideal.span ({g} : Set K[X])) :=
    (Ideal.isCoprime_span_singleton_iff f g).mpr hcop
  have hmul : Ideal.span ({f * g} : Set K[X]) =
      Ideal.span ({f} : Set K[X]) * Ideal.span ({g} : Set K[X]) := by
    rw [Ideal.span_singleton_mul_span_singleton]
  let eRing : (K[X] ⧸ Ideal.span {f * g}) ≃+*
      (K[X] ⧸ Ideal.span {f}) × (K[X] ⧸ Ideal.span {g}) :=
    (Ideal.quotEquivOfEq hmul).trans (Ideal.quotientMulEquivQuotientProd _ _ hcopI)
  refine
    { toFun := eRing
      invFun := eRing.symm
      left_inv := eRing.left_inv
      right_inv := eRing.right_inv
      map_add' := eRing.map_add
      map_smul' := fun p x ↦ ?_ }
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  change eRing (Ideal.Quotient.mk (Ideal.span {f * g}) (p * q)) =
    p • eRing (Ideal.Quotient.mk (Ideal.span {f * g}) q)
  rw [map_mul (Ideal.Quotient.mk (Ideal.span {f * g})), map_mul eRing]
  have hp : eRing (Ideal.Quotient.mk (Ideal.span {f * g}) p) =
      (Ideal.Quotient.mk _ p, Ideal.Quotient.mk _ p) := by ext <;> simp [eRing]
  rw [hp]; rfl

/-- Splitting off the head of `listQuotMod K (p :: L)`. -/
private noncomputable def listQuotModConsEquiv (p : K[X]) (L : List K[X]) :
    listQuotMod K (p :: L) ≃ₗ[K[X]] (K[X] ⧸ Ideal.span {p}) × listQuotMod K L where
  toFun v := (v ⟨0, Nat.zero_lt_succ _⟩, fun i ↦ v i.succ)
  invFun w := Fin.cases w.1 w.2
  left_inv _ := funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
  right_inv _ := Prod.ext rfl rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Permuting a list of polynomials gives a `K[X]`-linearly isomorphic `listQuotMod`. -/
private lemma nonempty_listQuotMod_perm {L₁ L₂ : List K[X]} (h : L₁.Perm L₂) :
    Nonempty (listQuotMod K L₁ ≃ₗ[K[X]] listQuotMod K L₂) := by
  induction h with
  | nil => exact ⟨LinearEquiv.refl K[X] _⟩
  | cons x _ ih =>
    rcases ih with ⟨e⟩
    exact ⟨(listQuotModConsEquiv x _).trans
      (((LinearEquiv.refl K[X] (K[X] ⧸ Ideal.span {x})).prodCongr e).trans
        (listQuotModConsEquiv x _).symm)⟩
  | swap x y L =>
    let Mx := K[X] ⧸ Ideal.span {x}
    let My := K[X] ⧸ Ideal.span {y}
    let ML := listQuotMod K L
    let e₁ := (listQuotModConsEquiv y (x :: L)).trans
      ((LinearEquiv.refl K[X] My).prodCongr (listQuotModConsEquiv x L))
    let e₂ := (LinearEquiv.prodAssoc K[X] My Mx ML).symm.trans
      (((LinearEquiv.prodComm K[X] My Mx).prodCongr (LinearEquiv.refl K[X] ML)).trans
        (LinearEquiv.prodAssoc K[X] Mx My ML))
    let e₃ := ((LinearEquiv.refl K[X] Mx).prodCongr (listQuotModConsEquiv y L).symm).trans
      (listQuotModConsEquiv x (y :: L)).symm
    exact ⟨e₁.trans (e₂.trans e₃)⟩
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨e₁⟩; rcases ih₂ with ⟨e₂⟩; exact ⟨e₁.trans e₂⟩

/-- Appending two lists of polynomials corresponds to the product of their `listQuotMod` modules. -/
private noncomputable def listQuotModAppendEquiv (L₁ L₂ : List K[X]) :
    listQuotMod K (L₁ ++ L₂) ≃ₗ[K[X]] listQuotMod K L₁ × listQuotMod K L₂ := by
  induction L₁ with
  | nil =>
    exact
      { toFun := fun v ↦ (fun i ↦ Fin.elim0 i, v)
        invFun := fun w ↦ w.2
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) rfl
        map_add' := fun _ _ ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) rfl
        map_smul' := fun _ _ ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) rfl }
  | cons p L₁ ih =>
    let Mp := K[X] ⧸ Ideal.span {p}
    exact (listQuotModConsEquiv p (L₁ ++ L₂)).trans
      (((LinearEquiv.refl K[X] Mp).prodCongr ih).trans
        ((LinearEquiv.prodAssoc K[X] Mp (listQuotMod K L₁) (listQuotMod K L₂)).symm.trans
          ((listQuotModConsEquiv p L₁).symm.prodCongr
            (LinearEquiv.refl K[X] (listQuotMod K L₂)))))

/-- A list of pairwise coprime polynomials has `listQuotMod` isomorphic to the single quotient by
its product. -/
private noncomputable def listQuotModProdEquiv :
    ∀ (L : List K[X]), L.Pairwise IsCoprime →
      listQuotMod K L ≃ₗ[K[X]] (K[X] ⧸ Ideal.span {L.prod})
  | [], _ =>
    { toFun := fun _ ↦ 0
      invFun := fun _ i ↦ Fin.elim0 i
      left_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun y ↦ by
        obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
        symm
        rw [List.prod_nil, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact one_dvd q
      map_add' := fun _ _ ↦ (add_zero 0).symm
      map_smul' := fun c _ ↦ (smul_zero c).symm }
  | p :: L, hpair => by
    rw [List.pairwise_cons] at hpair
    rcases hpair with ⟨hpL, hL⟩
    exact (listQuotModConsEquiv p L).trans
      (((LinearEquiv.refl K[X] (K[X] ⧸ Ideal.span {p})).prodCongr
          (listQuotModProdEquiv L hL)).trans
        (quotSpanMulLinearEquivProd (isCoprime_list_prod_right hpL)).symm)

/-- Extracting from a non-empty list of prime-power factors one maximal-exponent representative per
distinct irreducible base, leaving the remaining factors in `rest`. -/
private lemma extract_maximal_primePowers :
    ∀ (fs : List (PrimePowerFactor K)), fs ≠ [] →
      ∃ (chosen rest : List (PrimePowerFactor K)),
        chosen ≠ [] ∧
        fs.Perm (chosen ++ rest) ∧
        chosen.Pairwise (fun a b ↦ a.base ≠ b.base) ∧
        ∀ g ∈ rest, ∃ c ∈ chosen, g.base = c.base ∧ g.exp ≤ c.exp := by
  classical
  intro fs
  induction fs with
  | nil => intro h; exact absurd rfl h
  | cons f tail ih =>
    intro _
    by_cases htail : tail = []
    · subst htail
      exact ⟨[f], [], List.cons_ne_nil _ _, List.Perm.refl _, List.pairwise_singleton _ _, by simp⟩
    · obtain ⟨chosen, rest, hch_ne, hperm, hpair, hdom⟩ := ih htail
      by_cases hex : ∃ c ∈ chosen, c.base = f.base
      · rcases hex with ⟨c, hc_mem, hc_base⟩
        obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hc_mem
        by_cases hle : f.exp ≤ c.exp
        · refine ⟨l₁ ++ c :: l₂, f :: rest, hch_ne,
            (hperm.cons f).trans
              ((List.perm_middle (l₁ := l₁ ++ c :: l₂) (a := f) (l₂ := rest)).symm),
            hpair, fun g hg ↦ ?_⟩
          rcases List.mem_cons.mp hg with rfl | hg'
          · exact ⟨c, List.mem_append_right l₁ List.mem_cons_self, hc_base.symm, hle⟩
          · exact hdom g hg'
        · have hclt : c.exp ≤ f.exp := Nat.le_of_lt (Nat.not_le.mp hle)
          refine ⟨l₁ ++ f :: l₂, c :: rest, by simp, ?_, ?_, fun g hg ↦ ?_⟩
          · have hmid₁ : (f :: ((l₁ ++ c :: l₂) ++ rest)).Perm ((l₁ ++ f :: c :: l₂) ++ rest) := by
              rw [List.append_assoc, List.append_assoc]
              exact (List.perm_middle (l₁ := l₁) (a := f) (l₂ := (c :: l₂) ++ rest)).symm
            have hmid₂ : ((l₁ ++ f :: c :: l₂) ++ rest).Perm ((l₁ ++ f :: l₂) ++ (c :: rest)) := by
              have hswap : (c :: (l₂ ++ rest)).Perm (l₂ ++ (c :: rest)) := List.perm_middle.symm
              simpa [List.append_assoc] using List.Perm.append_left l₁ (hswap.cons f)
            exact (hperm.cons f).trans (hmid₁.trans hmid₂)
          · rw [List.pairwise_append] at hpair ⊢
            rcases hpair with ⟨hp₁, hp₂, hp₁₂⟩
            rw [List.pairwise_cons] at hp₂ ⊢
            refine ⟨hp₁, ⟨fun x hx ↦ hc_base ▸ hp₂.1 x hx, hp₂.2⟩, fun a ha b hb ↦ ?_⟩
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact hc_base ▸ hp₁₂ a ha c List.mem_cons_self
            · exact hp₁₂ a ha b (List.mem_cons_of_mem c hb')
          · rcases List.mem_cons.mp hg with rfl | hg'
            · exact ⟨f, List.mem_append_right l₁ List.mem_cons_self, hc_base, hclt⟩
            · obtain ⟨c', hc'_mem, hc'_base, hc'_le⟩ := hdom g hg'
              rcases List.mem_append.mp hc'_mem with hc'₁ | hc'₂
              · exact ⟨c', List.mem_append_left _ hc'₁, hc'_base, hc'_le⟩
              · rcases List.mem_cons.mp hc'₂ with rfl | hc'₃
                · exact ⟨f, List.mem_append_right l₁ List.mem_cons_self,
                    hc'_base.trans hc_base, hc'_le.trans hclt⟩
                · exact ⟨c', List.mem_append_right l₁ (List.mem_cons_of_mem f hc'₃),
                    hc'_base, hc'_le⟩
      · push Not at hex
        refine ⟨f :: chosen, rest, List.cons_ne_nil _ _, hperm.cons f,
          List.pairwise_cons.mpr ⟨fun c hc hfc ↦ hex c hc hfc.symm, hpair⟩, fun g hg ↦ ?_⟩
        obtain ⟨c, hc_mem, hc_base, hc_le⟩ := hdom g hg
        exact ⟨c, List.mem_cons_of_mem f hc_mem, hc_base, hc_le⟩

private noncomputable def quotSingletonEquivListQuotMod (p : K[X]) :
    (K[X] ⧸ Ideal.span {p}) ≃ₗ[K[X]] listQuotMod K [p] where
  toFun x i := Fin.cases x (fun j ↦ Fin.elim0 j) i
  invFun v := v ⟨0, Nat.one_pos⟩
  left_inv _ := rfl
  right_inv _ := funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  map_add' _ _ := funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) i
  map_smul' _ _ := funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.elim0 j) i

/-- Condensing any finite list of prime-power factors via CRT into an invariant-factor divisibility
chain `d₀ ∣ d₁ ∣ ⋯ ∣ d_{r-1}` of monic polynomials of degree `≥ 1`. -/
private lemma condense_primePowers :
    ∀ (n : ℕ) (fs : List (PrimePowerFactor K)), fs.length ≤ n →
      ∃ (inv : List K[X]),
        (∀ p ∈ inv, p.Monic ∧ 1 ≤ p.natDegree) ∧
        inv.Pairwise (· ∣ ·) ∧
        Nonempty (listQuotMod K (fs.map PrimePowerFactor.poly) ≃ₗ[K[X]] listQuotMod K inv) := by
  classical
  intro n
  induction n with
  | zero =>
    intro fs hlen
    obtain rfl : fs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    exact ⟨[], by simp, List.Pairwise.nil, ⟨LinearEquiv.refl K[X] _⟩⟩
  | succ n ih =>
    intro fs hlen
    by_cases hfs : fs = []
    · subst hfs; exact ⟨[], by simp, List.Pairwise.nil, ⟨LinearEquiv.refl K[X] _⟩⟩
    · obtain ⟨chosen, rest, hch_ne, hperm, hpair_base, hdom⟩ := extract_maximal_primePowers fs hfs
      have hch_pos : 0 < chosen.length := List.length_pos_of_ne_nil hch_ne
      have hlen_eq : fs.length = chosen.length + rest.length := by
        rw [hperm.length_eq, List.length_append]
      obtain ⟨inv₀, hinv₀_monic, hinv₀_pw, ⟨e₀⟩⟩ := ih rest (by omega)
      let dTop : K[X] := (chosen.map PrimePowerFactor.poly).prod
      have hdTop_monic : dTop.Monic := monic_list_prod_of_monic fun p hp ↦ by
        rcases List.mem_map.mp hp with ⟨c, _, rfl⟩; exact c.monic_poly
      have hdTop_deg : 1 ≤ dTop.natDegree := by
        cases hch : chosen with
        | nil => exact absurd hch hch_ne
        | cons c₀ cs =>
          have hmon_cs : (cs.map PrimePowerFactor.poly).prod.Monic :=
            monic_list_prod_of_monic fun p hp ↦ by
              rcases List.mem_map.mp hp with ⟨c, _, rfl⟩; exact c.monic_poly
          have hdTop_eq : dTop = c₀.poly * (cs.map PrimePowerFactor.poly).prod := by
            simp [dTop, hch]
          rw [hdTop_eq, c₀.monic_poly.natDegree_mul hmon_cs]
          exact le_trans c₀.one_le_natDegree (Nat.le_add_right _ _)
      have hpair_cop : (chosen.map PrimePowerFactor.poly).Pairwise IsCoprime :=
        List.Pairwise.map PrimePowerFactor.poly (fun _ _ ↦ isCoprime_poly_of_base_ne) hpair_base
      have hrest_dvd_dTop : ∀ g ∈ rest, g.poly ∣ dTop := fun g hg ↦ by
        obtain ⟨c, hc_mem, hc_base, hc_le⟩ := hdom g hg
        have hgc : g.poly ∣ c.poly := by
          rw [PrimePowerFactor.poly, PrimePowerFactor.poly, hc_base]
          exact pow_dvd_pow c.base hc_le
        exact hgc.trans (List.dvd_prod (List.mem_map_of_mem hc_mem))
      have hinv₀_dvd_dTop : ∀ q ∈ inv₀, q ∣ dTop := by
        intro q hq
        have hdTop_smul_rest : ∀ v : listQuotMod K (rest.map PrimePowerFactor.poly),
            dTop • v = 0 := fun v ↦ funext fun ⟨k, hk⟩ ↦ by
          change dTop • v ⟨k, hk⟩ = 0
          obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (v ⟨k, hk⟩)
          rw [← hr]
          change Ideal.Quotient.mk _ (dTop * r) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          rcases List.mem_map.mp (List.get_mem (rest.map PrimePowerFactor.poly) ⟨k, hk⟩) with
            ⟨g, hg_mem, hgk⟩
          exact hgk ▸ (hrest_dvd_dTop g hg_mem).trans (dvd_mul_right _ _)
        obtain ⟨idx, hidx⟩ := List.get_of_mem hq
        let w : listQuotMod K inv₀ :=
          Pi.single idx (Ideal.Quotient.mk (Ideal.span {inv₀.get idx}) 1)
        have hw0 : dTop • w = 0 := by
          rw [← e₀.apply_symm_apply w, ← e₀.map_smul, hdTop_smul_rest, map_zero]
        have hidx0 : (dTop • w) idx = 0 := congrFun hw0 idx
        have hw_idx : (dTop • w) idx =
            Ideal.Quotient.mk (Ideal.span {inv₀.get idx}) (dTop * 1) := by
          change dTop • w idx = _; simp only [w, Pi.single_eq_same]; rfl
        rw [hw_idx, mul_one, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
          hidx] at hidx0
        exact hidx0
      have hperm_map : (fs.map PrimePowerFactor.poly).Perm
          (chosen.map PrimePowerFactor.poly ++ rest.map PrimePowerFactor.poly) := by
        rw [← List.map_append]; exact hperm.map PrimePowerFactor.poly
      obtain ⟨ePerm⟩ := nonempty_listQuotMod_perm hperm_map
      refine ⟨inv₀ ++ [dTop], fun p hp ↦ ?_, ?_, ⟨?_⟩⟩
      · rcases List.mem_append.mp hp with hp₀ | hp₁
        · exact hinv₀_monic p hp₀
        · exact (List.mem_singleton.mp hp₁) ▸ ⟨hdTop_monic, hdTop_deg⟩
      · exact List.pairwise_append.mpr ⟨hinv₀_pw, List.pairwise_singleton _ dTop,
          fun a ha b hb ↦ (List.mem_singleton.mp hb) ▸ hinv₀_dvd_dTop a ha⟩
      · let eApp := listQuotModAppendEquiv
          (chosen.map PrimePowerFactor.poly) (rest.map PrimePowerFactor.poly)
        let eChosen := (listQuotModProdEquiv (chosen.map PrimePowerFactor.poly) hpair_cop).trans
          (quotSingletonEquivListQuotMod dTop)
        exact ePerm.trans (eApp.trans ((eChosen.prodCongr e₀).trans
          ((LinearEquiv.prodComm K[X] _ _).trans (listQuotModAppendEquiv inv₀ [dTop]).symm)))

private lemma list_to_quotMod {t : ℕ} (f : Fin t → K[X]) (ex : Fin t → ℕ)
    (hf_mon : ∀ j, (f j).Monic) (hf_irr : ∀ j, Irreducible (f j)) :
    ∃ fs : List (PrimePowerFactor K),
      Nonempty ((∀ j : Fin t, K[X] ⧸ Ideal.span {f j ^ ex j}) ≃ₗ[K[X]]
        listQuotMod K (fs.map PrimePowerFactor.poly)) := by
  induction t with
  | zero =>
    refine ⟨[], ⟨?_⟩⟩
    exact
      { toFun := fun _ i ↦ Fin.elim0 i
        invFun := fun _ j ↦ Fin.elim0 j
        left_inv := fun _ ↦ funext fun j ↦ Fin.elim0 j
        right_inv := fun _ ↦ funext fun i ↦ Fin.elim0 i
        map_add' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i
        map_smul' := fun _ _ ↦ funext fun i ↦ Fin.elim0 i }
  | succ t iht =>
    obtain ⟨fs', ⟨eTail⟩⟩ := iht (fun j ↦ f j.succ) (fun j ↦ ex j.succ)
      (fun j ↦ hf_mon j.succ) (fun j ↦ hf_irr j.succ)
    let M0 := K[X] ⧸ Ideal.span {f 0 ^ ex 0}
    let Mtail := ∀ j : Fin t, K[X] ⧸ Ideal.span {f j.succ ^ ex j.succ}
    let eSplit : (∀ j : Fin (t + 1), K[X] ⧸ Ideal.span {f j ^ ex j}) ≃ₗ[K[X]] M0 × Mtail :=
      { toFun := fun v ↦ (v 0, fun j ↦ v j.succ)
        invFun := fun w ↦ Fin.cases w.1 w.2
        left_inv := fun _ ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    by_cases hex0 : ex 0 = 0
    · have hsub : Subsingleton M0 := by
        dsimp only [M0]; rw [hex0, pow_zero, Ideal.span_singleton_one]; infer_instance
      let eDrop : (M0 × listQuotMod K (fs'.map PrimePowerFactor.poly)) ≃ₗ[K[X]]
          listQuotMod K (fs'.map PrimePowerFactor.poly) :=
        { toFun := fun w ↦ w.2
          invFun := fun v ↦ (0, v)
          left_inv := fun ⟨u, _⟩ ↦ Prod.ext (Subsingleton.elim 0 u) rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      exact ⟨fs', ⟨eSplit.trans (((LinearEquiv.refl K[X] M0).prodCongr eTail).trans eDrop)⟩⟩
    · let pf : PrimePowerFactor K :=
        ⟨f 0, ex 0, hf_mon 0, hf_irr 0, Nat.one_le_iff_ne_zero.mpr hex0⟩
      exact ⟨pf :: fs', ⟨eSplit.trans (((LinearEquiv.refl K[X] M0).prodCongr eTail).trans
        (listQuotModConsEquiv pf.poly (fs'.map PrimePowerFactor.poly)).symm)⟩⟩

/-- Power `K`-basis of `K[X] ⧸ Ideal.span {p}` for a monic polynomial `p : K[X]`. -/
private noncomputable def quotSpanMonicBasis {p : K[X]} (hp : p.Monic) :
    Module.Basis (Fin p.natDegree) K (K[X] ⧸ Ideal.span {p}) :=
  AdjoinRoot.powerBasisAux' hp

private lemma quotSpanMonicBasis_apply {p : K[X]} (hp : p.Monic) (i : Fin p.natDegree) :
    quotSpanMonicBasis hp i = Ideal.Quotient.mk (Ideal.span {p}) (X ^ i.1) := by
  have h : (AdjoinRoot.powerBasisAux' hp) i = (AdjoinRoot.root p) ^ (i : ℕ) :=
    (AdjoinRoot.powerBasis' hp).basis_eq_pow i
  exact h.trans (map_pow (AdjoinRoot.mk p) X i.1).symm

private lemma toMatrix_lmul_X_quotSpanMonicBasis {p : K[X]} {m : ℕ} (hp : p.Monic)
    (hm : 1 ≤ m) (hdeg : p.natDegree = m) :
    LinearMap.toMatrix
      ((quotSpanMonicBasis hp).reindex (finCongr hdeg))
      ((quotSpanMonicBasis hp).reindex (finCongr hdeg))
      ((DistribSMul.toLinearMap K[X] (K[X] ⧸ Ideal.span {p}) (X : K[X])).restrictScalars K) =
      companion m p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hm)
  let b := (quotSpanMonicBasis hp).reindex (finCongr hdeg)
  let u : Module.End K (K[X] ⧸ Ideal.span {p}) :=
    (DistribSMul.toLinearMap K[X] (K[X] ⧸ Ideal.span {p}) (X : K[X])).restrictScalars K
  refine LinearMap.toMatrix_eq_companion_of_krylov b u hp hdeg (fun j ↦ ?_) ?_
  · simp only [b, u, Module.Basis.reindex_apply, finCongr_symm, finCongr_apply,
      quotSpanMonicBasis_apply, Fin.val_cast, LinearMap.restrictScalars_apply,
      DistribSMul.toLinearMap_apply]
    change Ideal.Quotient.mk (Ideal.span {p}) (X * X ^ j.castSucc.1) =
      Ideal.Quotient.mk (Ideal.span {p}) (X ^ j.succ.1)
    rw [Fin.val_castSucc, Fin.val_succ, pow_succ']
  · have hb0 : b 0 = Ideal.Quotient.mk (Ideal.span {p}) 1 := by simp [b, quotSpanMonicBasis_apply]
    have haeval : ∀ q : K[X], Polynomial.aeval u q (b 0) =
        Ideal.Quotient.mk (Ideal.span {p}) q := by
      intro q
      induction q using Polynomial.induction_on' with
      | add f g hf hg => rw [map_add, LinearMap.add_apply, hf, hg, map_add]
      | monomial i c =>
        rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          LinearMap.smul_apply, hb0]
        have hpow : ∀ t : ℕ, (u ^ t) (Ideal.Quotient.mk (Ideal.span {p}) 1) =
            Ideal.Quotient.mk (Ideal.span {p}) (X ^ t) := fun t ↦ by
          induction t with
          | zero => simp
          | succ t iht =>
            rw [pow_succ', mul_apply_eq_comp, iht]
            change Ideal.Quotient.mk (Ideal.span {p}) (X * X ^ t) = _
            rw [pow_succ']
        rw [hpow i, ← C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul]
        exact (map_smul (Ideal.Quotient.mkₐ K (Ideal.span {p})) c (X ^ i)).symm
    rw [haeval p, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- Coordinate matrix of a diagonal endomorphism on `∀ s : Fin r, M s` with respect to
`Pi.basis b` is `Matrix.blockDiagonal' (fun s ↦ toMatrix (b s) (b s) (f s))`. -/
private lemma toMatrix_pi_basis_diag {r : ℕ} {M : Fin r → Type*}
    [∀ s, AddCommGroup (M s)] [∀ s, Module K (M s)]
    {m : Fin r → ℕ} (b : ∀ s : Fin r, Module.Basis (Fin (m s)) K (M s))
    (f : ∀ s : Fin r, Module.End K (M s)) :
    LinearMap.toMatrix (Pi.basis b) (Pi.basis b)
      { toFun := fun v s ↦ f s (v s)
        map_add' := fun u v ↦ funext fun s ↦ map_add (f s) (u s) (v s)
        map_smul' := fun c v ↦ funext fun s ↦ map_smul (f s) c (v s) } =
      blockDiagonal' fun s ↦ LinearMap.toMatrix (b s) (b s) (f s) := by
  ext ⟨s, i⟩ ⟨t, j⟩
  rw [LinearMap.toMatrix_apply, Pi.basis_apply, Pi.basis_repr]
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hts : t = s
  · subst hts; rw [Pi.single_eq_same, blockDiagonal'_apply_eq, LinearMap.toMatrix_apply]
  · rw [Pi.single_eq_of_ne (Ne.symm hts), map_zero, map_zero, Finsupp.zero_apply,
      blockDiagonal'_apply_ne _ _ _ (Ne.symm hts)]

private lemma isTorsion_aeval_toLin' {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    Module.IsTorsion K[X] (Module.AEval' (toLin' A)) := by
  intro v
  refine ⟨⟨A.charpoly, mem_nonZeroDivisors_of_ne_zero (charpoly_monic A).ne_zero⟩, ?_⟩
  apply (Module.AEval'.of (toLin' A)).symm.injective
  rw [map_zero]
  change Polynomial.aeval (toLin' A) A.charpoly ((Module.AEval'.of (toLin' A)).symm v) = 0
  have hu_eq : Polynomial.aeval (toLin' A) A.charpoly =
      toLin' (Polynomial.aeval A A.charpoly) :=
    Polynomial.aeval_algHom_apply
      (toLinAlgEquiv' : Matrix (Fin n) (Fin n) K ≃ₐ[K] Module.End K (Fin n → K)).toAlgHom
      A A.charpoly
  rw [hu_eq, aeval_self_charpoly, map_zero, LinearMap.zero_apply]

private lemma exists_monic_primePower_pi {k : ℕ} (q : Fin k → K[X])
    (hq_irr : ∀ j, Irreducible (q j)) (ex : Fin k → ℕ) :
    ∃ (f : Fin k → K[X]),
      (∀ j, (f j).Monic) ∧ (∀ j, Irreducible (f j)) ∧
      Nonempty ((∀ j : Fin k, K[X] ⧸ Ideal.span {q j ^ ex j}) ≃ₗ[K[X]]
        ∀ j : Fin k, K[X] ⧸ Ideal.span {f j ^ ex j}) := by
  let f (j : Fin k) : K[X] := q j * C (leadingCoeff (q j))⁻¹
  have hf_mon (j : Fin k) : (f j).Monic :=
    monic_mul_leadingCoeff_inv (hq_irr j).ne_zero
  have hassoc (j : Fin k) : Associated (q j) (f j) := by
    have hu : IsUnit (C (leadingCoeff (q j))⁻¹) :=
      isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr (hq_irr j).ne_zero)).isUnit
    exact associated_mul_unit_right (q j) _ hu
  have hf_irr (j : Fin k) : Irreducible (f j) := (hassoc j).irreducible (hq_irr j)
  have hspan_eq (j : Fin k) : Ideal.span {q j ^ ex j} = Ideal.span {f j ^ ex j} := by
    rcases hassoc j with ⟨u, hu⟩
    exact Ideal.span_singleton_eq_span_singleton.mpr
      ⟨u ^ ex j, by rw [← hu, mul_pow, Units.val_pow_eq_pow_val]⟩
  exact ⟨f, hf_mon, hf_irr,
    ⟨LinearEquiv.piCongrRight fun j ↦ Submodule.quotEquivOfEq _ _ (hspan_eq j)⟩⟩

/-- Decomposing `Module.AEval' (toLin' A)` into an invariant-factor `listQuotMod K inv`. -/
private lemma exists_invariantFactor_listQuotMod {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    ∃ (inv : List K[X]),
      (∀ p ∈ inv, p.Monic ∧ 1 ≤ p.natDegree) ∧
      inv.Pairwise (· ∣ ·) ∧
      Nonempty (Module.AEval' (toLin' A) ≃ₗ[K[X]] listQuotMod K inv) := by
  classical
  obtain ⟨ι, hFintype, p, hp_irr, e, ⟨eDir⟩⟩ :=
    Module.equiv_directSum_of_isTorsion (R := K[X]) (M := Module.AEval' (toLin' A))
      (isTorsion_aeval_toLin' A)
  let _ : Fintype ι := hFintype
  let eqFin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let e1 : (⨁ i : ι, K[X] ⧸ Ideal.span {p i ^ e i}) ≃ₗ[K[X]]
      ∀ i : ι, K[X] ⧸ Ideal.span {p i ^ e i} :=
    DirectSum.linearEquivFunOnFintype K[X] ι _
  let e2 := LinearEquiv.piCongrLeft' K[X] (fun i : ι ↦ K[X] ⧸ Ideal.span {p i ^ e i}) eqFin
  obtain ⟨f, hf_mon, hf_irr, ⟨e3⟩⟩ :=
    exists_monic_primePower_pi (fun j ↦ p (eqFin.symm j))
      (fun j ↦ hp_irr (eqFin.symm j)) (fun j ↦ e (eqFin.symm j))
  obtain ⟨fs, ⟨eFs⟩⟩ := list_to_quotMod f (fun j ↦ e (eqFin.symm j)) hf_mon hf_irr
  obtain ⟨inv, hinv_props, hinv_pw, ⟨eCond⟩⟩ := condense_primePowers fs.length fs le_rfl
  exact ⟨inv, hinv_props, hinv_pw, ⟨eDir.trans (e1.trans (e2.trans (e3.trans (eFs.trans eCond))))⟩⟩

/-- **Invariant-Factor Rational Canonical Form over Fields.** Every `n × n` matrix `A` over a field
`K` is `GL (Fin n) K`-similar to a block-diagonal Frobenius companion matrix
`PaperLib.Matrix.blockCompanion m d hsum` whose invariant factors `d : Fin r → K[X]` are monic
polynomials of positive degrees `m s = (d s).natDegree` summing to `n`, forming a divisibility
chain `d i ∣ d j` for `i ≤ j`, with `∏ s, d s = A.charpoly`. -/
theorem exists_isSimilar_blockCompanion {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    ∃ (r : ℕ) (m : Fin r → ℕ) (d : Fin r → K[X]) (hsum : ∑ s : Fin r, m s = n),
      (∀ s : Fin r, (d s).Monic) ∧
      (∀ s : Fin r, 1 ≤ m s) ∧
      (∀ s : Fin r, (d s).natDegree = m s) ∧
      (∀ ⦃i j : Fin r⦄, i ≤ j → d i ∣ d j) ∧
      (∏ s : Fin r, d s = A.charpoly) ∧
      A.IsSimilar (blockCompanion m d hsum) := by
  obtain ⟨inv, hinv_props, hinv_pw, ⟨eMod⟩⟩ := exists_invariantFactor_listQuotMod A
  let r : ℕ := inv.length
  let d : Fin r → K[X] := fun s ↦ inv.get s
  let m : Fin r → ℕ := fun s ↦ (d s).natDegree
  have hd_monic : ∀ s : Fin r, (d s).Monic := fun s ↦ (hinv_props (d s) (List.get_mem _ s)).1
  have hm_pos : ∀ s : Fin r, 1 ≤ m s := fun s ↦ (hinv_props (d s) (List.get_mem _ s)).2
  have hd_deg : ∀ s : Fin r, (d s).natDegree = m s := fun _ ↦ rfl
  have hd_chain : ∀ ⦃i j : Fin r⦄, i ≤ j → d i ∣ d j := fun i j hij ↦
    (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ dvd_rfl) (List.pairwise_iff_get.mp hinv_pw i j)
  let eK : (Fin n → K) ≃ₗ[K] listQuotMod K inv :=
    (Module.AEval'.of (toLin' A)).trans (eMod.restrictScalars K)
  let bBlock (s : Fin r) : Module.Basis (Fin (m s)) K (K[X] ⧸ Ideal.span {d s}) :=
    (quotSpanMonicBasis (hd_monic s)).reindex (finCongr (hd_deg s))
  let bSigma : Module.Basis (Σ s : Fin r, Fin (m s)) K (listQuotMod K inv) := Pi.basis bBlock
  let bPull : Module.Basis (Σ s : Fin r, Fin (m s)) K (Fin n → K) := bSigma.map eK.symm
  have hsum : ∑ s : Fin r, m s = n := by
    have hcard := Module.finrank_eq_card_basis bPull
    rw [Module.finrank_fin_fun, Fintype.card_sigma] at hcard
    simpa using hcard.symm
  let eIdx : (Σ s : Fin r, Fin (m s)) ≃ Fin n := finSigmaFinEquiv.trans (finCongr hsum)
  let bFin : Module.Basis (Fin n) K (Fin n → K) := bPull.reindex eIdx
  let xEnd : Module.End K (listQuotMod K inv) :=
    { toFun := fun w s ↦
        ((DistribSMul.toLinearMap K[X] (K[X] ⧸ Ideal.span {d s}) (X : K[X])).restrictScalars K)
          (w s)
      map_add' := fun u v ↦ funext fun s ↦ smul_add (X : K[X]) (u s) (v s)
      map_smul' := fun c v ↦ funext fun s ↦ smul_comm (X : K[X]) c (v s) }
  have hconj : eK.conj (toLin' A) = xEnd := by
    apply LinearMap.ext
    intro w
    funext s
    rw [LinearEquiv.conj_apply_apply]
    have h2 : eK (toLin' A (eK.symm w)) =
        eMod (Module.AEval'.of (toLin' A)
          (toLin' A ((Module.AEval'.of (toLin' A)).symm (eMod.symm w)))) := rfl
    rw [h2, ← Module.AEval'.X_smul_of, LinearEquiv.apply_symm_apply, eMod.map_smul,
      eMod.apply_symm_apply]
    rfl
  have htoMat_pull : LinearMap.toMatrix bPull bPull (toLin' A) =
      blockDiagonal' fun s : Fin r ↦ companion (m s) (d s) := by
    have hpull : LinearMap.toMatrix bPull bPull (toLin' A) =
        LinearMap.toMatrix bSigma bSigma (eK.conj (toLin' A)) := by
      ext p q
      simp [bPull, LinearMap.toMatrix_apply, LinearEquiv.conj_apply]
    rw [hpull, hconj, toMatrix_pi_basis_diag bBlock (fun s ↦
      (DistribSMul.toLinearMap K[X] (K[X] ⧸ Ideal.span {d s}) (X : K[X])).restrictScalars K)]
    congr 1; ext s : 1
    exact toMatrix_lmul_X_quotSpanMonicBasis (hd_monic s) (hm_pos s) (hd_deg s)
  have htoMat_fin : LinearMap.toMatrix bFin bFin (toLin' A) = blockCompanion m d hsum := by
    ext i j
    rw [LinearMap.toMatrix_apply, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply]
    have hentry := congrFun (congrFun htoMat_pull (eIdx.symm i)) (eIdx.symm j)
    rw [LinearMap.toMatrix_apply] at hentry
    exact hentry.trans rfl
  have hsim : A.IsSimilar (blockCompanion m d hsum) :=
    htoMat_fin ▸ isSimilar_toMatrix_of_basis A bFin
  have hchar : ∏ s : Fin r, d s = A.charpoly := by
    rw [← charpoly_blockCompanion hsum hd_monic hd_deg, hsim.charpoly_eq]
  exact ⟨r, m, d, hsum, hd_monic, hm_pos, hd_deg, hd_chain, hchar, hsim⟩

end RationalCanonicalField

/-! ### Section 3: Fillmore's Prescribed-Diagonal Similarity Theorem over Fields -/

section FillmoreField

private lemma exists_two_le_of_notMem_range_scalar_blockCompanion {R : Type*} [CommRing R]
    [Nontrivial R] {r n : ℕ} {m : Fin r → ℕ} {d : Fin r → R[X]}
    (hsum : ∑ s : Fin r, m s = n) (hd_monic : ∀ s : Fin r, (d s).Monic)
    (hm_pos : ∀ s : Fin r, 1 ≤ m s) (hd_deg : ∀ s : Fin r, (d s).natDegree = m s)
    (hd_chain : ∀ ⦃i j : Fin r⦄, i ≤ j → d i ∣ d j) (hn2 : 2 ≤ n)
    (hnot_ann : ∀ c : R, Polynomial.aeval (blockCompanion m d hsum) (X - C c) ≠ 0) :
    ∃ s : Fin r, 2 ≤ m s := by
  by_contra! hlt
  have hr_pos : 0 < r := by
    by_contra hr0
    obtain rfl : r = 0 := Nat.eq_zero_of_not_pos hr0
    simp at hsum; omega
  let sLast : Fin r := ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos⟩
  have hm1 : ∀ s : Fin r, m s = 1 := fun s ↦ le_antisymm (Nat.lt_succ_iff.mp (hlt s)) (hm_pos s)
  have hdeg_last : (d sLast).natDegree = 1 := (hd_deg sLast).trans (hm1 sLast)
  let c : R := -(d sLast).coeff 0
  have hdLast_eq : d sLast = X - C c := by
    ext i
    rcases i with _ | _ | i
    · simp [c]
    · have h1 : (d sLast).coeff 1 = 1 := by
        rw [← hdeg_last, coeff_natDegree, (hd_monic sLast).leadingCoeff]
      simp [h1]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : (d sLast).natDegree < i + 2)]
      simp [coeff_X]
  have hdvd_all : ∀ s : Fin r, d s ∣ X - C c := fun s ↦
    hdLast_eq ▸ hd_chain (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt s.2))
  exact hnot_ann c
    ((aeval_blockCompanion_eq_zero_iff hsum hd_monic hm_pos hd_deg (X - C c)).mpr hdvd_all)

private lemma eq_scalar_of_aeval_X_sub_C_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) R} {c : R} (h : Polynomial.aeval M (X - C c) = 0) :
    M = Matrix.scalar (Fin n) c := by
  rw [map_sub, aeval_X, aeval_C] at h
  ext i j
  have hij := congrFun (congrFun (sub_eq_zero.mp h) i) j
  simpa [Algebra.algebraMap_eq_smul_one, scalar_apply, diagonal_apply, Matrix.one_apply] using hij

/-- **Fillmore's Theorem over Fields.** Let `K` be a field and `A : Matrix (Fin n) (Fin n) K` be a
non-scalar matrix (`A ∉ Set.range (Matrix.scalar (Fin n))`). For any prescribed tuple
`γ : Fin n → K` whose sum equals `A.trace`, there exists a matrix `B : Matrix (Fin n) (Fin n) K`
with `B.diag = γ` such that `A.IsSimilar B`. -/
theorem exists_diag_eq_and_isSimilar_of_notMem_range_scalar {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hA : A ∉ Set.range (Matrix.scalar (Fin n)))
    (γ : Fin n → K) (hγ : ∑ i : Fin n, γ i = A.trace) :
    ∃ B : Matrix (Fin n) (Fin n) K, B.diag = γ ∧ A.IsSimilar B := by
  obtain ⟨r, m, d, hsum, hd_monic, hm_pos, hd_deg, hd_chain, _, hsim⟩ :=
    exists_isSimilar_blockCompanion A
  have h2 : ∃ s : Fin r, 2 ≤ m s :=
    exists_two_le_of_notMem_range_scalar_blockCompanion hsum hd_monic hm_pos hd_deg hd_chain
      (two_le_of_notMem_range_scalar hA) fun c hc ↦
        hA ⟨c,
          (eq_scalar_of_aeval_X_sub_C_eq_zero ((IsSimilar.aeval_eq_zero_iff hsim _).mpr hc)).symm⟩
  obtain ⟨i, j, hij, hCij⟩ := exists_offDiag_eq_one_blockCompanion m d hsum h2
  obtain ⟨B, hB_diag, hsim_CB⟩ :=
    exists_diag_eq_and_isSimilar_of_offDiag_eq_one ⟨i, j, hij, hCij⟩ γ
      (hγ.trans hsim.trace_eq)
  exact ⟨B, hB_diag, hsim.trans hsim_CB⟩

end FillmoreField

end PaperLib.Matrix

/-! ### Section 4: Monic Divisor Descent and Integral Rational Canonical Form -/

namespace PaperLib.Polynomial

/-- **Monic Divisor Descent over Integrally Closed Rings.** Let `R` be an integrally closed
commutative ring with fraction field `K`. If `p : R[X]` is monic and `q : K[X]` is a monic divisor
of `p.map (algebraMap R K)`, then there exists a unique polynomial `q₀ : R[X]` lifting `q` along
`algebraMap R K`, and moreover `q₀` is monic and divides `p` in `R[X]`. -/
theorem existsUnique_monic_map_eq_of_dvd_map {R : Type*} [CommRing R]
    [IsIntegrallyClosed R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {p : R[X]} (hp : p.Monic) {q : K[X]} (hq : q.Monic)
    (hdvd : q ∣ p.map (algebraMap R K)) :
    ∃! q₀ : R[X], q₀.map (algebraMap R K) = q ∧ q₀.Monic ∧ q₀ ∣ p := by
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  obtain ⟨q₀, hq₀_eq⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hp hdvd
  rw [hq.leadingCoeff, C_1, mul_one] at hq₀_eq
  have hq₀_monic : q₀.Monic := hinj <| by
    rw [← leadingCoeff_map_of_injective hinj, hq₀_eq, hq.leadingCoeff, map_one]
  have hq₀_dvd : q₀ ∣ p :=
    hp.dvd_of_fraction_map_dvd_fraction_map (K := K) hq₀_monic (hq₀_eq ▸ hdvd)
  refine ⟨q₀, ⟨hq₀_eq, hq₀_monic, hq₀_dvd⟩, fun q₁ ⟨hq₁_eq, _, _⟩ ↦ ?_⟩
  exact _root_.Polynomial.map_injective (algebraMap R K) hinj (hq₁_eq.trans hq₀_eq.symm)

end PaperLib.Polynomial

namespace PaperLib.Matrix

open _root_.Matrix

section IntegrallyClosed

variable {R : Type*} [CommRing R] [IsIntegrallyClosed R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- **Integral Rational Canonical Form over the Fraction Field of an Integrally Closed Domain.**
Let `R` be an integrally closed domain with fraction field `K`. For every
`A : Matrix (Fin n) (Fin n) R`, the rational canonical form of `A.map (algebraMap R K)` descends to
monic invariant factors `d₀ : Fin r → R[X]` over `R` forming a divisibility chain `d₀ i ∣ d₀ j`
(`i ≤ j`) with `∏ s, d₀ s = A.charpoly`, such that `A.map (algebraMap R K)` is `GL (Fin n) K`-
similar to `(blockCompanion m d₀ hsum).map (algebraMap R K)`. -/
theorem exists_isSimilar_map_blockCompanion_of_isIntegrallyClosed {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    ∃ (r : ℕ) (m : Fin r → ℕ) (d₀ : Fin r → R[X]) (hsum : ∑ s : Fin r, m s = n),
      (∀ s : Fin r, (d₀ s).Monic) ∧
      (∀ s : Fin r, 1 ≤ m s) ∧
      (∀ s : Fin r, (d₀ s).natDegree = m s) ∧
      (∀ ⦃i j : Fin r⦄, i ≤ j → d₀ i ∣ d₀ j) ∧
      (∏ s : Fin r, d₀ s = A.charpoly) ∧
      (A.map (algebraMap R K)).IsSimilar
        ((blockCompanion m d₀ hsum).map (algebraMap R K)) := by
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  obtain ⟨r, m, d, hsum, hd_monic, hm_pos, hd_deg, hd_chain, hd_prod, hsim⟩ :=
    exists_isSimilar_blockCompanion (A.map (algebraMap R K))
  have hchar_map : (A.map (algebraMap R K)).charpoly = A.charpoly.map (algebraMap R K) :=
    charpoly_map A (algebraMap R K)
  have hd_dvd_char : ∀ s : Fin r, d s ∣ A.charpoly.map (algebraMap R K) := fun s ↦ by
    rw [← hchar_map, ← hd_prod]; exact Finset.dvd_prod_of_mem d (Finset.mem_univ s)
  have hlift : ∀ s : Fin r,
      ∃ q₀ : R[X], q₀.map (algebraMap R K) = d s ∧ q₀.Monic ∧ q₀ ∣ A.charpoly := fun s ↦
    (PaperLib.Polynomial.existsUnique_monic_map_eq_of_dvd_map (K := K) (charpoly_monic A)
      (hd_monic s) (hd_dvd_char s)).exists
  choose d₀ hd₀_map hd₀_monic _ using hlift
  have hd₀_deg : ∀ s : Fin r, (d₀ s).natDegree = m s := fun s ↦ by
    rw [← hd_deg s, ← hd₀_map s, (hd₀_monic s).natDegree_map (algebraMap R K)]
  have hd₀_chain : ∀ ⦃i j : Fin r⦄, i ≤ j → d₀ i ∣ d₀ j := fun i j hij ↦
    (hd₀_monic j).dvd_of_fraction_map_dvd_fraction_map (K := K) (hd₀_monic i)
      (by rw [hd₀_map i, hd₀_map j]; exact hd_chain hij)
  have hd₀_prod : ∏ s : Fin r, d₀ s = A.charpoly :=
    _root_.Polynomial.map_injective (algebraMap R K) hinj <| by
      rw [_root_.Polynomial.map_prod, ← hchar_map, ← hd_prod]
      exact Finset.prod_congr rfl fun s _ ↦ hd₀_map s
  refine ⟨r, m, d₀, hsum, hd₀_monic, hm_pos, hd₀_deg, hd₀_chain, hd₀_prod, ?_⟩
  rwa [blockCompanion_map m d₀ hsum (algebraMap R K), funext hd₀_map]

variable [IsDomain R]

/-- If `A : Matrix (Fin n) (Fin n) R` is non-scalar over an integrally closed domain `R` with
fraction field `K`, then `A.map (algebraMap R K)` is `GL (Fin n) K`-similar to the image of a
matrix `C : Matrix (Fin n) (Fin n) R` over `R` possessing at least one off-diagonal entry equal
to `1`. -/
theorem exists_offDiag_eq_one_and_isSimilar_map_of_isIntegrallyClosed {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : A ∉ Set.range (Matrix.scalar (Fin n))) :
    ∃ C : Matrix (Fin n) (Fin n) R,
      (∃ i j : Fin n, i ≠ j ∧ C i j = 1) ∧
      (A.map (algebraMap R K)).IsSimilar (C.map (algebraMap R K)) := by
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  have hn2 : 2 ≤ n := two_le_of_notMem_range_scalar hA
  have hAK_not_scalar : A.map (algebraMap R K) ∉ Set.range (Matrix.scalar (Fin n)) := by
    rintro ⟨c, hc⟩
    let i₀ : Fin n := ⟨0, by omega⟩
    have hc0 : c = algebraMap R K (A i₀ i₀) := by simpa using congrFun (congrFun hc i₀) i₀
    refine hA ⟨A i₀ i₀, Matrix.ext fun i j ↦ hinj ?_⟩
    have hij := hc0 ▸ congrFun (congrFun hc i) j
    by_cases h : i = j
    · subst h; simpa using hij
    · simpa [scalar_apply, diagonal_apply_ne _ h] using hij
  obtain ⟨r, m, d₀, hsum, hd₀_monic, hm_pos, hd₀_deg, hd₀_chain, _, hsim⟩ :=
    exists_isSimilar_map_blockCompanion_of_isIntegrallyClosed (K := K) A
  have h2 : ∃ s : Fin r, 2 ≤ m s :=
    exists_two_le_of_notMem_range_scalar_blockCompanion hsum hd₀_monic hm_pos hd₀_deg hd₀_chain hn2
      fun c hc ↦ hAK_not_scalar ⟨algebraMap R K c, (isSimilar_scalar_right_iff.mp <| by
        convert hsim; ext i j; rw [map_apply, eq_scalar_of_aeval_X_sub_C_eq_zero hc]
        by_cases h : i = j <;> simp [h, scalar_apply]).symm⟩
  exact ⟨blockCompanion m d₀ hsum, exists_offDiag_eq_one_blockCompanion m d₀ hsum h2, hsim⟩

end IntegrallyClosed

/-! ### Section 5: Concrete `Fin 2` and `Fin 3` Benchmarks over `ℚ` and `ℤ` -/

section Benchmarks

/-- Concrete `Fin 2` benchmark over `ℚ`: the non-scalar symmetric matrix `[[1, 2], [2, 4]]` has
non-trivial similarity class realizing the trace-compatible diagonal `![0, 5]` via Fillmore's
theorem. -/
theorem exists_diag_finTwo_rat_benchmark :
    ∃ B : Matrix (Fin 2) (Fin 2) ℚ,
      B.diag = ![(0 : ℚ), 5] ∧ (Matrix.of ![![(1 : ℚ), 2], ![2, 4]]).IsSimilar B := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![(1 : ℚ), 2], ![2, 4]]
  have hA : A ∉ Set.range (Matrix.scalar (Fin 2)) := by
    rintro ⟨c, hc⟩; simpa [A, scalar_apply] using congrFun (congrFun hc 0) 1
  have htr : ∑ i : Fin 2, (![(0 : ℚ), 5] i) = A.trace := by
    simp [A, Matrix.trace, Fin.sum_univ_two]; norm_num
  exact exists_diag_eq_and_isSimilar_of_notMem_range_scalar hA ![(0 : ℚ), 5] htr

/-- Concrete `Fin 3` benchmark over `ℚ`: the non-zero nilpotent Jordan block
`[[0, 1, 0], [0, 0, 1], [0, 0, 0]]` is similar over `ℚ` to a matrix with trace-zero diagonal
`![1, 2, -3]`. -/
theorem exists_diag_finThree_rat_nilpotent :
    ∃ B : Matrix (Fin 3) (Fin 3) ℚ,
      B.diag = ![(1 : ℚ), 2, -3] ∧
        (Matrix.of ![![(0 : ℚ), 1, 0], ![0, 0, 1], ![0, 0, 0]]).IsSimilar B := by
  let A : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of ![![(0 : ℚ), 1, 0], ![0, 0, 1], ![0, 0, 0]]
  have hA : A ∉ Set.range (Matrix.scalar (Fin 3)) := by
    rintro ⟨c, hc⟩; simpa [A, scalar_apply] using congrFun (congrFun hc 0) 1
  have htr : ∑ i : Fin 3, (![(1 : ℚ), 2, -3] i) = A.trace := by
    simp [A, Matrix.trace, Fin.sum_univ_three]; norm_num
  exact exists_diag_eq_and_isSimilar_of_notMem_range_scalar hA ![(1 : ℚ), 2, -3] htr

/-- Concrete `Fin 2` integral descent benchmark over `ℤ` and `ℚ`: the integer matrix
`[[1, 2], [4, 3]]` (whose off-diagonal entries are both even, so it has no unit off-diagonal entry
over `ℤ`) becomes `GL (Fin 2) ℚ`-similar over `ℚ` to the image of an integer matrix possessing an
off-diagonal entry equal to `1`. -/
theorem exists_offDiag_eq_one_finTwo_int_map_rat :
    ∃ C : Matrix (Fin 2) (Fin 2) ℤ,
      (∃ i j : Fin 2, i ≠ j ∧ C i j = 1) ∧
      ((Matrix.of ![![(1 : ℤ), 2], ![4, 3]]).map (algebraMap ℤ ℚ)).IsSimilar
        (C.map (algebraMap ℤ ℚ)) :=
  exists_offDiag_eq_one_and_isSimilar_map_of_isIntegrallyClosed
    nonScalarIdeal_finTwo_int_eq_span_two.1

end Benchmarks

end PaperLib.Matrix
