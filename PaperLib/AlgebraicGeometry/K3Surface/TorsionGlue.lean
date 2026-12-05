module

public import PaperLib.AlgebraicGeometry.Surface.EllipticSurface.KodairaFibre
public import TauCeti.LinearAlgebra.IntegralLattice.Rank24.ReferenceLattices

/-!
# K3 Torsion Glue Codes, Prime Torsion Bounds, and Niemeier Root Separation

This module formalizes the Shimada--Nishiyama ADE torsion glue-minimum theory on elliptic K3
surfaces: fibre-root rigidity for K3 torsion glue codes, the disjoint-section Shioda height bound
via coset minima, Shimada's sharp prime torsion bound $p \in \{2, 3, 5, 7\}$ under
$e(\mathcal{F}) \le 24$, explicit semistable K3 realizations for $p \in \{2, 3, 5, 7\}$, and
Niemeier root-count separation together with the minimum-norm bound $\ge 4$ on sublattices of the
rootless Leech lattice.

## Main definitions

* `PaperLib.DynkinType.IsK3TorsionGlueCode`, `PaperLib.DynkinType.k3TorsionSaturationLattice`:
  K3 torsion glue codes and their glued primitive saturation lattices $\overline{R}_H$.
* `PaperLib.ReductionSymbol.totalRootDeterminant`, `PaperLib.ReductionSymbol.cyclicGlueMin`,
  `PaperLib.ReductionSymbol.primeTorsionLocalWeight`: total fibre root determinant, cyclic coset
  minimum, and local prime-$p$ torsion weight.
* `PaperLib.ReductionSymbol.k3PrimeTorsion2Fibres`, `k3PrimeTorsion3Fibres`,
  `k3PrimeTorsion5Fibres`, `k3PrimeTorsion7Fibres`, and `PaperLib.DynkinType.k3Prime2GlueCode`,
  `k3Prime3GlueCode`, `k3Prime5GlueCode`, `k3Prime7GlueCode`: explicit semistable K3 configurations
  and genuine K3 torsion glue codes realizing $p = 2, 3, 5, 7$.

## Main results

* `PaperLib.DynkinType.image_vectorsOfNorm_two_k3TorsionSaturationLattice`,
  `PaperLib.DynkinType.span_vectorsOfNorm_two_k3TorsionSaturationLattice`: norm-$2$ fibre-root
  rigidity for glued saturation lattices $\overline{R}_H$.
* `PaperLib.DynkinType.four_sub_sum_norm_le_four_sub_sum_glueMinimum`,
  `PaperLib.DynkinType.four_sub_sum_norm_eq_zero_iff_of_norm_eq_glueMinimum`: disjoint-section
  Shioda height bound $4 - \sum_i B(v_i, v_i) \le 4 - \sum_i \mu_{t_i}(a_i)$ and $\mu(a) = 4$
  torsion criterion.
* `PaperLib.ReductionSymbol.prime_mem_two_three_five_seven_of_k3_torsion`,
  `PaperLib.ReductionSymbol.not_k3_prime_torsion_of_eleven_le`: Shimada's sharp prime torsion bound
  $p \in \{2, 3, 5, 7\}$ on elliptic K3 surfaces.
* `PaperLib.NiemeierType.niemeier_classification_and_leech_separation`,
  `PaperLib.IntegralLattice.minimum_le_integralNorm_restrict`,
  `PaperLib.four_le_integralNorm_restrict_leechLattice`: Niemeier root-count separation of the Leech
  row and the minimum nonzero integral norm bound $\ge 4$ on sublattices of `TauCeti.leechLattice`.

## References

* I. Shimada, *On elliptic K3 surfaces*, Michigan Math. J. **47** (2000), 423--446,
  DOI: 10.1307/mmj/1030132587.
* K. Nishiyama, *The Jacobian fibrations on some K3 surfaces and their Mordell-Weil groups*,
  Japan. J. Math. (N.S.) **22** (1996), 293--347, DOI: 10.4099/math1924.22.293.
* T. Shioda, *On the Mordell-Weil lattices*, Comment. Math. Univ. St. Paul. **39** (1990),
  211--240.

## Tags

K3 surface, elliptic fibration, Mordell-Weil torsion, glue code, Niemeier lattice, Leech lattice
-/

public section

namespace PaperLib
open TauCeti

namespace DynkinType
open TauCeti.DynkinType TauCeti.IntegralLattice

section K3TorsionGlueCode
variable {ι : Type*} [Fintype ι] (t : ι → DynkinType) (ht : ∀ i, (t i).IsSimplyLaced)
/-- A subgroup $H \subseteq \bigoplus_{i \in \iota} A_{Q(t_i)}$ of the glue-word quadratic module
is a **K3 torsion glue code** when $H$ is quadratically isotropic, every nonzero glue word
$w \in H \setminus \{0\}$ satisfies $\mu(w) = \sum_i \mu_{t_i}(w_i) \ge 4$, and
$\sum_i \mathrm{rank}(t_i) \le 18$. -/
def IsK3TorsionGlueCode
    (H : AddSubgroup (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i))) : Prop :=
  (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)).IsIsotropic H ∧
    (∀ w ∈ H, w ≠ 0 → 4 ≤ ∑ i, (t i).glueMinimum (ht i) (w i)) ∧ ∑ i, (t i).rank ≤ 18

/-- Definitional characterization of `IsK3TorsionGlueCode t ht H`. -/
@[grind =] theorem isK3TorsionGlueCode_iff
    (H : AddSubgroup (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i))) :
    IsK3TorsionGlueCode t ht H ↔
      (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)).IsIsotropic H ∧
        (∀ w ∈ H, w ≠ 0 → 4 ≤ ∑ i, (t i).glueMinimum (ht i) (w i)) ∧ ∑ i, (t i).rank ≤ 18 :=
  Iff.rfl

section Projections
variable {t ht} {H : AddSubgroup (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i))}
/-- A K3 torsion glue code is quadratically isotropic in the glue-word quadratic module. -/
theorem IsK3TorsionGlueCode.isIsotropic (hK3 : IsK3TorsionGlueCode t ht H) :
    (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)).IsIsotropic H := hK3.1

/-- Every nonzero glue word in a K3 torsion glue code has total coset minimum at least $4$. -/
theorem IsK3TorsionGlueCode.four_le_sum_glueMinimum (hK3 : IsK3TorsionGlueCode t ht H)
    {w : FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)}
    (hw : w ∈ H) (hw0 : w ≠ 0) : 4 ≤ ∑ i, (t i).glueMinimum (ht i) (w i) := hK3.2.1 w hw hw0

/-- A K3 torsion glue code has total ADE root-lattice rank at most $18$. -/
theorem IsK3TorsionGlueCode.sum_rank_le_eighteen (hK3 : IsK3TorsionGlueCode t ht H) :
    ∑ i, (t i).rank ≤ 18 := hK3.2.2
end Projections

/-- The zero glue subgroup is a K3 torsion glue code whenever the total rank is at most $18$. -/
theorem isK3TorsionGlueCode_bot_iff :
    IsK3TorsionGlueCode t ht ⊥ ↔ ∑ i, (t i).rank ≤ 18 := by
  rw [isK3TorsionGlueCode_iff]
  exact ⟨fun h ↦ h.2.2, fun hrank ↦ ⟨FiniteQuadraticModule.isIsotropic_bot _,
    fun w hw hw0 ↦ absurd (AddSubgroup.mem_bot.mp hw) hw0, hrank⟩⟩

section SaturationLattice
variable (hv : ∀ i, (t i).Valid)
  (H : AddSubgroup (FiniteQuadraticModule.pi fun i ↦ (t i).glueAlphabet (ht i)))
  (hK3 : IsK3TorsionGlueCode t ht H)
/-- The glued primitive saturation lattice $\overline{R}_H$ attached to a K3 torsion glue code $H$
over a finite family $t$ of valid simply-laced Dynkin components. -/
@[expose] noncomputable def k3TorsionSaturationLattice :
    IntegralLattice (∀ i, Fin (t i).rank → ℚ) :=
  gluedLattice t ht hv H hK3.isIsotropic

/-- Unfolding identity for `k3TorsionSaturationLattice`. -/
theorem k3TorsionSaturationLattice_def :
    k3TorsionSaturationLattice t ht hv H hK3 = gluedLattice t ht hv H hK3.isIsotropic := rfl

/-- The bilinear form of `k3TorsionSaturationLattice` coincides with that of the orthogonal-sum
root lattice $\bigoplus_i Q(t_i)$. -/
@[simp, grind =] theorem k3TorsionSaturationLattice_form :
    (k3TorsionSaturationLattice t ht hv H hK3).form =
      (pi fun i ↦ (t i).rootLattice (ht i)).form :=
  gluedLattice_form t ht hv H hK3.isIsotropic

/-- The orthogonal sum $R_t = \bigoplus_i Q(t_i)$ lies inside $\overline{R}_H$. -/
theorem carrier_le_k3TorsionSaturationLattice_carrier :
    (pi fun i ↦ (t i).rootLattice (ht i)).carrier ≤
      (k3TorsionSaturationLattice t ht hv H hK3).carrier :=
  carrier_le_gluedLattice_carrier t ht hv H hK3.isIsotropic

/-- The K3 torsion saturation lattice $\overline{R}_H$ is even. -/
theorem isEven_k3TorsionSaturationLattice : (k3TorsionSaturationLattice t ht hv H hK3).IsEven :=
  isEven_gluedLattice t ht hv H hK3.isIsotropic

/-- The K3 torsion saturation lattice $\overline{R}_H$ is positive definite. -/
theorem isPosDef_k3TorsionSaturationLattice : (k3TorsionSaturationLattice t ht hv H hK3).IsPosDef :=
  isPosDef_gluedLattice t ht hv H hK3.isIsotropic

/-- The K3 torsion saturation lattice $\overline{R}_H$ has rank $\sum_i \mathrm{rank}(t_i)$. -/
@[simp] theorem finrank_k3TorsionSaturationLattice :
    Module.finrank ℤ (k3TorsionSaturationLattice t ht hv H hK3) = ∑ i, (t i).rank :=
  finrank_gluedLattice t ht hv H hK3.isIsotropic

/-- The K3 torsion saturation lattice $\overline{R}_H$ has rank at most $18$. -/
theorem finrank_k3TorsionSaturationLattice_le_eighteen :
    Module.finrank ℤ (k3TorsionSaturationLattice t ht hv H hK3) ≤ 18 :=
  (finrank_k3TorsionSaturationLattice t ht hv H hK3).trans_le hK3.sum_rank_le_eighteen

/-- The index $[\overline{R}_H : R_t]$ equals $|H|$. -/
theorem relIndex_k3TorsionSaturationLattice :
    (pi fun i ↦ (t i).rootLattice (ht i)).carrier.toAddSubgroup.relIndex
        (k3TorsionSaturationLattice t ht hv H hK3).carrier.toAddSubgroup = Nat.card H :=
  relIndex_gluedLattice t ht hv H hK3.isIsotropic

include hv in
/-- The discriminant of $\bigoplus_i Q(t_i)$ equals $\prod_i |\det(t_i)|$. -/
theorem discriminant_pi_rootLattice :
    (pi fun i ↦ (t i).rootLattice (ht i)).discriminant =
      ∏ i, (t i).cartanMatrix.det.natAbs :=
  (natCard_discriminantGroup _).symm.trans
    ((Nat.card_congr (glueWordIsometry t ht hv).toLinearEquiv.toEquiv.symm).trans
      (natCard_pi_glueAlphabet t ht hv))

/-- Discriminant scaling $\mathrm{disc}(\overline{R}_H) \cdot |H|^2 = \prod_i |\det(t_i)|$. -/
theorem discriminant_k3TorsionSaturationLattice_mul_natCard_sq :
    (k3TorsionSaturationLattice t ht hv H hK3).discriminant * Nat.card H ^ 2 =
      ∏ i, (t i).cartanMatrix.det.natAbs := by
  rw [← discriminant_pi_rootLattice t ht hv]
  have heq := discriminant_eq_mul_relIndex_sq (pi fun i ↦ (t i).rootLattice (ht i))
    (k3TorsionSaturationLattice t ht hv H hK3)
    (k3TorsionSaturationLattice_form t ht hv H hK3).symm
    (carrier_le_k3TorsionSaturationLattice_carrier t ht hv H hK3)
  rwa [relIndex_k3TorsionSaturationLattice, eq_comm] at heq

include hv hK3 in
/-- For any K3 torsion glue code $H$, $|H|^2$ divides $\prod_i |\det(t_i)|$. -/
theorem natCard_sq_dvd_prod_det_of_isK3TorsionGlueCode :
    Nat.card H ^ 2 ∣ ∏ i, (t i).cartanMatrix.det.natAbs :=
  ⟨(k3TorsionSaturationLattice t ht hv H hK3).discriminant,
    (discriminant_k3TorsionSaturationLattice_mul_natCard_sq t ht hv H hK3).symm.trans
      (mul_comm _ _)⟩

include hv hK3 in
/-- For any K3 torsion glue code $H$, $|H|$ divides $\prod_i |\det(t_i)|$. -/
theorem natCard_dvd_prod_det_of_isK3TorsionGlueCode :
    Nat.card H ∣ ∏ i, (t i).cartanMatrix.det.natAbs :=
  (dvd_pow_self (Nat.card H) (by decide : 2 ≠ 0)).trans
    (natCard_sq_dvd_prod_det_of_isK3TorsionGlueCode t ht hv H hK3)

/-- **Fibre-root shell preservation**: gluing along $H$ adds no norm-$n$ vectors for $n < 4$. -/
theorem image_vectorsOfNorm_k3TorsionSaturationLattice_eq {n : ℚ} (hn : n < 4) :
    (fun x : k3TorsionSaturationLattice t ht hv H hK3 ↦ (x : ∀ i, Fin (t i).rank → ℚ)) ''
        (k3TorsionSaturationLattice t ht hv H hK3).vectorsOfNorm n =
      (fun x : pi fun i ↦ (t i).rootLattice (ht i) ↦ (x : ∀ i, Fin (t i).rank → ℚ)) ''
        (pi fun i ↦ (t i).rootLattice (ht i)).vectorsOfNorm n :=
  image_vectorsOfNorm_gluedLattice_eq t ht hv H hK3.isIsotropic hK3.2.1 hn

/-- **Fibre-root rigidity (norm-$2$ shell)**: $\overline{R}_H$ and $R_t$ share the same norm-$2$
roots in the ambient rational vector space. -/
theorem image_vectorsOfNorm_two_k3TorsionSaturationLattice :
    (fun x : k3TorsionSaturationLattice t ht hv H hK3 ↦ (x : ∀ i, Fin (t i).rank → ℚ)) ''
        (k3TorsionSaturationLattice t ht hv H hK3).vectorsOfNorm 2 =
      (fun x : pi fun i ↦ (t i).rootLattice (ht i) ↦ (x : ∀ i, Fin (t i).rank → ℚ)) ''
        (pi fun i ↦ (t i).rootLattice (ht i)).vectorsOfNorm 2 :=
  image_vectorsOfNorm_k3TorsionSaturationLattice_eq t ht hv H hK3 (by norm_num)

/-- **Fibre-root rigidity ($\mathbb{Z}$-span)**: the norm-$2$ roots of $\overline{R}_H$ span
$R_t = \bigoplus_i Q(t_i)$. -/
theorem span_vectorsOfNorm_two_k3TorsionSaturationLattice :
    Submodule.span ℤ
        ((fun x : k3TorsionSaturationLattice t ht hv H hK3 ↦ (x : ∀ i, Fin (t i).rank → ℚ)) ''
          (k3TorsionSaturationLattice t ht hv H hK3).vectorsOfNorm 2) =
      (pi fun i ↦ (t i).rootLattice (ht i)).carrier :=
  span_vectorsOfNorm_two_gluedLattice t ht hv H hK3.isIsotropic hK3.2.1 (by norm_num)
end SaturationLattice
end K3TorsionGlueCode

section DisjointSectionHeight
/-- Every dual vector $v \in Q(t)^\vee$ in glue class $a \in A_{Q(t)}$ has norm $\ge \mu_t(a)$. -/
theorem glueMinimum_le_norm_of_mk_eq {t : DynkinType} (hv : t.Valid) (ht : t.IsSimplyLaced)
    (v : (t.rootLattice ht).dualCarrier) (a : t.glueAlphabet ht)
    (ha : t.glueAlphabetIsometry hv ht a = Submodule.Quotient.mk v) :
    t.glueMinimum ht a ≤ (t.rootLattice ht).norm v :=
  (t.isLeast_glueMinimum hv ht a).2 ⟨v, ha.symm, (norm_apply _ _).symm⟩

/-- **Disjoint section Shioda height upper bound**: for any dual representatives
$v_i \in Q(t_i)^\vee$ in glue classes $a_i \in A_{Q(t_i)}$,
$4 - \sum_i B_{Q(t_i)}(v_i, v_i) \le 4 - \sum_i \mu_{t_i}(a_i)$. -/
theorem four_sub_sum_norm_le_four_sub_sum_glueMinimum {ι : Type*} [Fintype ι]
    (t : ι → DynkinType) (hv : ∀ i, (t i).Valid) (ht : ∀ i, (t i).IsSimplyLaced)
    (v : ∀ i, ((t i).rootLattice (ht i)).dualCarrier) (a : ∀ i, (t i).glueAlphabet (ht i))
    (ha : ∀ i, (t i).glueAlphabetIsometry (hv i) (ht i) (a i) = Submodule.Quotient.mk (v i)) :
    4 - ∑ i, ((t i).rootLattice (ht i)).norm (v i) ≤
      4 - ∑ i, (t i).glueMinimum (ht i) (a i) := by
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    glueMinimum_le_norm_of_mk_eq (hv i) (ht i) (v i) (a i) (ha i)
  linarith

/-- **Disjoint section $\mu(a) = 4$ torsion criterion**: when $B_{Q(t_i)}(v_i, v_i) =
\mu_{t_i}(a_i)$ for every $i$, $4 - \sum_i B_{Q(t_i)}(v_i, v_i) = 0 \iff
\sum_i \mu_{t_i}(a_i) = 4$. -/
theorem four_sub_sum_norm_eq_zero_iff_of_norm_eq_glueMinimum {ι : Type*} [Fintype ι]
    (t : ι → DynkinType) (ht : ∀ i, (t i).IsSimplyLaced)
    (v : ∀ i, ((t i).rootLattice (ht i)).dualCarrier) (a : ∀ i, (t i).glueAlphabet (ht i))
    (hmin : ∀ i, ((t i).rootLattice (ht i)).norm (v i) = (t i).glueMinimum (ht i) (a i)) :
    4 - ∑ i, ((t i).rootLattice (ht i)).norm (v i) = 0 ↔
      ∑ i, (t i).glueMinimum (ht i) (a i) = 4 := by
  simp only [hmin]; constructor <;> intro h <;> linarith

/-- Any glue word $a$ whose total coset minimum equals $4$ is nonzero. -/
theorem ne_zero_of_sum_glueMinimum_eq_four {ι : Type*} [Fintype ι]
    (t : ι → DynkinType) (ht : ∀ i, (t i).IsSimplyLaced) {a : ∀ i, (t i).glueAlphabet (ht i)}
    (h : ∑ i, (t i).glueMinimum (ht i) (a i) = 4) : a ≠ 0 := by
  rintro rfl; simp only [Pi.zero_apply, glueMinimum_zero, Finset.sum_const_zero] at h
  norm_num at h
end DisjointSectionHeight
end DynkinType

namespace ReductionSymbol
open TauCeti.ReductionSymbol
section TotalRootDeterminant
/-- Total ADE fibre root determinant $D_{\mathrm{fib}}(\mathcal{F}) :=
\prod_{s \in \mathcal{F}} d(s) \in \mathbb{N}$ of a Kodaira fibre multiset. -/
@[expose] def totalRootDeterminant (fibres : Multiset ReductionSymbol) : ℕ :=
  (fibres.map rootDeterminant).prod

/-- Unfolding identity for `totalRootDeterminant`. -/
theorem totalRootDeterminant_def (fibres : Multiset ReductionSymbol) :
    totalRootDeterminant fibres = (fibres.map rootDeterminant).prod := rfl

/-- The total root determinant of the empty fibre multiset is $1$. -/
@[simp, grind =] theorem totalRootDeterminant_zero : totalRootDeterminant 0 = 1 := rfl

/-- Prepending a Kodaira symbol `s` multiplies `totalRootDeterminant` by `s.rootDeterminant`. -/
@[simp, grind =] theorem totalRootDeterminant_cons (s : ReductionSymbol)
    (fibres : Multiset ReductionSymbol) :
    totalRootDeterminant (s ::ₘ fibres) = rootDeterminant s * totalRootDeterminant fibres := by
  simp [totalRootDeterminant]

/-- The total root determinant of a singleton fibre multiset `{s}` is `rootDeterminant s`. -/
@[simp, grind =] theorem totalRootDeterminant_singleton (s : ReductionSymbol) :
    totalRootDeterminant {s} = rootDeterminant s := by simp [totalRootDeterminant]

/-- `totalRootDeterminant` is multiplicative under multiset addition. -/
@[simp, grind =] theorem totalRootDeterminant_add (f₁ f₂ : Multiset ReductionSymbol) :
    totalRootDeterminant (f₁ + f₂) = totalRootDeterminant f₁ * totalRootDeterminant f₂ := by
  simp [totalRootDeterminant]

/-- The total root determinant of `n` copies of `s` is `rootDeterminant s ^ n`. -/
@[simp, grind =] theorem totalRootDeterminant_replicate (n : ℕ) (s : ReductionSymbol) :
    totalRootDeterminant (Multiset.replicate n s) = rootDeterminant s ^ n := by
  simp [totalRootDeterminant]

/-- Every Kodaira fibre multiset satisfies $1 \le D_{\mathrm{fib}}(\mathcal{F})$. -/
theorem one_le_totalRootDeterminant (fibres : Multiset ReductionSymbol) :
    1 ≤ totalRootDeterminant fibres := by
  induction fibres using Multiset.induction_on with
  | empty => simp
  | cons s fs ih =>
    exact totalRootDeterminant_cons s fs ▸ Nat.mul_le_mul (one_le_rootDeterminant s) ih

/-- On any additive or smooth Kodaira symbol, `rootDeterminant` is at most $4$. -/
theorem rootDeterminant_le_four_of_not_isMultiplicative {s : ReductionSymbol}
    (hs : ¬ IsMultiplicative s) : rootDeterminant s ≤ 4 := by
  cases s with
  | I n =>
    cases n with
    | zero => decide
    | succ m => exact absurd (by simp : IsMultiplicative (I (m + 1))) hs
  | _ => simp

/-- **Prime-divisor dichotomy of `rootDeterminant`**: if $p \ge 5$ divides `rootDeterminant s`,
then $s = \mathrm{I}_{n p}$ for some $n \ge 1$. -/
theorem exists_eq_I_mul_of_prime_dvd_rootDeterminant {p : ℕ} {s : ReductionSymbol}
    (hdvd : p ∣ rootDeterminant s) (hp5 : 5 ≤ p) : ∃ n : ℕ, 1 ≤ n ∧ s = .I (n * p) := by
  cases s with
  | I m =>
    cases m with
    | zero =>
      simp only [rootDeterminant_def, show max 1 0 = 1 by omega] at hdvd
      have := Nat.le_of_dvd (by omega) hdvd; omega
    | succ k =>
      simp only [rootDeterminant_def, show max 1 (k + 1) = k + 1 by omega] at hdvd
      obtain ⟨n, hn⟩ := hdvd
      refine ⟨n, ?_, congrArg TauCeti.ReductionSymbol.I (hn.trans (mul_comm p n))⟩
      rcases eq_or_ne n 0 with rfl | hne <;> omega
  | _ =>
    simp only [rootDeterminant_def] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd; omega
end TotalRootDeterminant

section CyclicGlueMin
/-- Cyclic $A_{n-1}$ coset minimum weight $\mu_{\mathrm{cyc}}(n, k) :=
\overline{k}(n - \overline{k}) / n \in \mathbb{Q}$ ($\overline{k} = k \bmod n$), guarded at
$n = 0$. -/
@[expose] def cyclicGlueMin (n k : ℕ) : ℚ :=
  if n = 0 then 0 else ((k % n : ℕ) : ℚ) * ((n : ℚ) - ((k % n : ℕ) : ℚ)) / (n : ℚ)

/-- Unfolding identity for `cyclicGlueMin`. -/
theorem cyclicGlueMin_def (n k : ℕ) :
    cyclicGlueMin n k =
      if n = 0 then 0 else ((k % n : ℕ) : ℚ) * ((n : ℚ) - ((k % n : ℕ) : ℚ)) / (n : ℚ) := rfl

/-- At the guarded index $n = 0$, `cyclicGlueMin 0 k` vanishes. -/
@[simp, grind =] theorem cyclicGlueMin_zero_left (k : ℕ) : cyclicGlueMin 0 k = 0 := rfl

/-- The zero coset has cyclic coset minimum $0$. -/
@[simp, grind =] theorem cyclicGlueMin_zero_right (n : ℕ) : cyclicGlueMin n 0 = 0 := by
  simp [cyclicGlueMin]

/-- For $1 \le n$, `cyclicGlueMin n k` equals $\overline{k}(n - \overline{k}) / n$. -/
theorem cyclicGlueMin_of_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    cyclicGlueMin n k = ((k % n : ℕ) : ℚ) * ((n : ℚ) - ((k % n : ℕ) : ℚ)) / (n : ℚ) := by
  simp [cyclicGlueMin, show n ≠ 0 by omega]

/-- `cyclicGlueMin n k` depends only on $k \bmod n$. -/
@[simp, grind =] theorem cyclicGlueMin_mod (n k : ℕ) :
    cyclicGlueMin n (k % n) = cyclicGlueMin n k := by
  by_cases hn : n = 0 <;> simp [cyclicGlueMin, hn]

/-- The cyclic coset minimum $\mu_{\mathrm{cyc}}(n, k)$ is nonnegative for all $n, k$. -/
theorem cyclicGlueMin_nonneg (n k : ℕ) : 0 ≤ cyclicGlueMin n k := by
  by_cases hn : n = 0
  · simp [hn]
  · rw [cyclicGlueMin_of_pos (by omega)]
    have hlt : ((k % n : ℕ) : ℚ) < (n : ℚ) := by exact_mod_cast Nat.mod_lt k (by omega)
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (Nat.cast_nonneg _)

/-- Scaling law $\mu_{\mathrm{cyc}}(k p, k b) = k \cdot \mu_{\mathrm{cyc}}(p, b)$ for
$k \ge 1$ and $p \ge 1$. -/
theorem cyclicGlueMin_mul_left {k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) (b : ℕ) :
    cyclicGlueMin (k * p) (k * b) = (k : ℚ) * cyclicGlueMin p b := by
  have hkp : k * p ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hp0 : p ≠ 0 := by omega
  have hkQ : (k : ℚ) ≠ 0 := by positivity
  have hpQ : (p : ℚ) ≠ 0 := by positivity
  simp only [cyclicGlueMin, hkp, hp0, ↓reduceIte, Nat.mul_mod_mul_left, Nat.cast_mul]
  field_simp

/-- Compatibility of `cyclicGlueMin (n + 1)` with `(TauCeti.DynkinType.A n).glueMinimum`. -/
theorem cyclicGlueMin_succ_eq_glueMinimum_A (n k : ℕ) :
    cyclicGlueMin (n + 1) k =
      (TauCeti.DynkinType.A n).glueMinimum (TauCeti.DynkinType.isSimplyLaced_A n)
        (k : ZMod (n + 1)) := by
  rw [cyclicGlueMin_of_pos (by omega), TauCeti.DynkinType.glueMinimum_A, ZMod.val_natCast,
    Nat.cast_add, Nat.cast_one]
end CyclicGlueMin

section PrimeTorsion
/-- Local prime-$p$ torsion coset minimum weight $\mu_s(p, b) \in \mathbb{Q}$ attached to a Kodaira
symbol `s` and local residue label $b$: $0$ whenever $p \nmid d(s)$,
$\mu_{\mathrm{cyc}}(n, (n / p)(b \bmod p))$ on $\mathrm{I}_n$ ($n \ge 1$) when $p \mid n$, and on
additive symbols with $p \mid d(s)$ the minimal nonzero coset norm of `s` when $b \not\equiv 0
\pmod p$ ($0$ when $b \equiv 0 \pmod p$). -/
@[expose] def primeTorsionLocalWeight (p : ℕ) (s : ReductionSymbol) (b : ℕ) : ℚ :=
  if ¬ p ∣ rootDeterminant s then 0
  else match s with
    | .I 0 | .II | .IIStar => 0
    | .I (m + 1) => cyclicGlueMin (m + 1) (((m + 1) / p) * (b % p))
    | .III => if b % p = 0 then 0 else 1 / 2
    | .IV => if b % p = 0 then 0 else 2 / 3
    | .IStar _ => if b % p = 0 then 0 else 1
    | .IVStar => if b % p = 0 then 0 else 4 / 3
    | .IIIStar => if b % p = 0 then 0 else 3 / 2

/-- Unfolding identity for `primeTorsionLocalWeight`. -/
theorem primeTorsionLocalWeight_def (p : ℕ) (s : ReductionSymbol) (b : ℕ) :
    primeTorsionLocalWeight p s b =
      if ¬ p ∣ rootDeterminant s then 0
      else match s with
        | .I 0 | .II | .IIStar => 0
        | .I (m + 1) => cyclicGlueMin (m + 1) (((m + 1) / p) * (b % p))
        | .III => if b % p = 0 then 0 else 1 / 2
        | .IV => if b % p = 0 then 0 else 2 / 3
        | .IStar _ => if b % p = 0 then 0 else 1
        | .IVStar => if b % p = 0 then 0 else 4 / 3
        | .IIIStar => if b % p = 0 then 0 else 3 / 2 := rfl

/-- Whenever $p \nmid d(s)$, the local prime-$p$ torsion weight vanishes. -/
theorem primeTorsionLocalWeight_of_not_dvd {p : ℕ} {s : ReductionSymbol} (b : ℕ)
    (h : ¬ p ∣ rootDeterminant s) : primeTorsionLocalWeight p s b = 0 := by
  rw [primeTorsionLocalWeight_def, ite_eq_left_iff]; exact fun hn ↦ absurd h hn

/-- At local residue label $b = 0$, `primeTorsionLocalWeight` vanishes. -/
@[simp, grind =] theorem primeTorsionLocalWeight_zero_right (p : ℕ) (s : ReductionSymbol) :
    primeTorsionLocalWeight p s 0 = 0 := by
  by_cases hdvd : p ∣ rootDeterminant s
  · rw [primeTorsionLocalWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd hdvd h]
    cases s with
    | I n => cases n <;> simp
    | _ => simp
  · exact primeTorsionLocalWeight_of_not_dvd 0 hdvd

/-- On `.I n` ($1 \le n$) with $p \mid n$, `primeTorsionLocalWeight` equals
`cyclicGlueMin n ((n / p) * (b % p))`. -/
theorem primeTorsionLocalWeight_I_of_dvd {p n : ℕ} (hn : 1 ≤ n) (hdvd : p ∣ n) (b : ℕ) :
    primeTorsionLocalWeight p (.I n) b = cyclicGlueMin n ((n / p) * (b % p)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hnot : ¬ ¬ p ∣ rootDeterminant (TauCeti.ReductionSymbol.I (m + 1)) := by
    rw [not_not, rootDeterminant_def]; simpa [show max 1 (m + 1) = m + 1 by omega] using hdvd
  rw [primeTorsionLocalWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

/-- Local prime-$p$ torsion weights are nonnegative for all $p$, `s`, and $b$. -/
theorem primeTorsionLocalWeight_nonneg (p : ℕ) (s : ReductionSymbol) (b : ℕ) :
    0 ≤ primeTorsionLocalWeight p s b := by
  by_cases hdvd : p ∣ rootDeterminant s
  · rw [primeTorsionLocalWeight_def, ite_eq_right_iff.mpr fun h ↦ absurd hdvd h]
    cases s with
    | I n =>
      cases n with
      | zero => rfl
      | succ m => exact cyclicGlueMin_nonneg _ _
    | II | IIStar => rfl
    | _ => dsimp only; split_ifs <;> norm_num
  · rw [primeTorsionLocalWeight_of_not_dvd b hdvd]

private lemma primeTorsionLocalWeight_mul_le {p : ℕ} (hp5 : 5 ≤ p)
    (s : ReductionSymbol) (b : ℕ) :
    ∃ k r : ℕ, k * p ≤ eulerNumber s ∧ r < p ∧
      (p : ℚ) * primeTorsionLocalWeight p s b = (k : ℚ) * (r : ℚ) * ((p : ℚ) - (r : ℚ)) := by
  by_cases hdvd : p ∣ rootDeterminant s
  · obtain ⟨k, hk1, rfl⟩ := exists_eq_I_mul_of_prime_dvd_rootDeterminant hdvd hp5
    refine ⟨k, b % p, by simp, Nat.mod_lt b (by omega), ?_⟩
    have hp1 : 1 ≤ p := by omega
    have hkp1 : 1 ≤ k * p := Nat.mul_le_mul hk1 hp1
    rw [primeTorsionLocalWeight_I_of_dvd hkp1 ⟨k, (mul_comm p k).symm⟩ b,
      Nat.mul_div_cancel k (by omega), cyclicGlueMin_mul_left hk1 hp1 (b % p)]
    have hp0 : p ≠ 0 := by omega
    have hpQ : (p : ℚ) ≠ 0 := by positivity
    simp only [cyclicGlueMin, hp0, ↓reduceIte, Nat.mod_mod]
    field_simp
  · refine ⟨0, 0, by simp, by omega, ?_⟩
    rw [primeTorsionLocalWeight_of_not_dvd b hdvd]; ring

private lemma not_sum_two_rem_eq_44 :
    ¬ ∃ r₁ r₂ : Fin 11, r₁.val * (11 - r₁.val) + r₂.val * (11 - r₂.val) = 44 := by decide

private lemma sum_fin_eulerNumber_eq (fibres : List ReductionSymbol) :
    ∑ i : Fin fibres.length, eulerNumber fibres[i] =
      totalEulerNumber (↑fibres : Multiset ReductionSymbol) := by
  induction fibres with
  | nil => simp
  | cons s fs ih =>
    rw [← Multiset.cons_coe, totalEulerNumber_cons]
    exact (Fin.sum_univ_succ fun i : Fin (fs.length + 1) ↦ eulerNumber (s :: fs)[i]).trans
      (congrArg (eulerNumber s + ·) ih)

private lemma false_of_prime_dvd_rem_mul_sub {p r c : ℕ} (hp : p.Prime) (hr : r < p)
    (hc : 0 < c) (heq : p * c = r * (p - r)) : False := by
  have hp_pos : 0 < p * c := Nat.mul_pos hp.pos hc
  rcases hp.dvd_mul.mp ⟨c, heq.symm⟩ with hd1 | hd2
  · rw [Nat.eq_zero_of_dvd_of_lt hd1 hr, zero_mul] at heq; exact hp_pos.ne' heq
  · by_cases hr0 : r = 0
    · rw [hr0, zero_mul] at heq; exact hp_pos.ne' heq
    · have := Nat.eq_zero_of_dvd_of_lt hd2 (by omega); omega

/-- **Shimada's Sharp Prime Torsion Theorem on Elliptic K3 Surfaces**: if $p$ is prime, `fibres` is
a Kodaira fibre list with total Euler number $e(\mathcal{F}) \le 24$, and local order-dividing-$p$
labels `b` have total coset-minimum weight $\mu = \sum_i \mu_{s_i}(p, b_i) \ge 4$ that is an even
integer ($\mu = 2 m$ for some $m \in \mathbb{Z}$), then $p \in \{2, 3, 5, 7\}$. -/
theorem prime_mem_two_three_five_seven_of_k3_torsion {p : ℕ} (hp : p.Prime)
    (fibres : List ReductionSymbol) (b : Fin fibres.length → ℕ)
    (heul : totalEulerNumber (↑fibres : Multiset ReductionSymbol) ≤ 24)
    (hge : 4 ≤ ∑ i : Fin fibres.length, primeTorsionLocalWeight p fibres[i] (b i))
    (heven : ∃ m : ℤ,
      ∑ i : Fin fibres.length, primeTorsionLocalWeight p fibres[i] (b i) = 2 * (m : ℚ)) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  by_contra! hp_not
  rcases hp_not with ⟨hp2, hp3, hp5_ne, hp7_ne⟩
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    by_cases h4 : p = 4
    · subst h4; exact absurd hp (by decide)
    · omega
  have hp11 : 11 ≤ p := by
    by_contra hlt
    interval_cases p <;> first | exact hp5_ne rfl | exact hp7_ne rfl | exact absurd hp (by decide)
  choose k r hke hrlt hpeq using fun i : Fin fibres.length ↦
    primeTorsionLocalWeight_mul_le hp5 fibres[i] (b i)
  have hK : (∑ i : Fin fibres.length, k i) * p ≤ 24 := by
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun i _ ↦ hke i).trans
      ((sum_fin_eulerNumber_eq fibres).trans_le heul)
  obtain ⟨m, hm⟩ := heven
  have hm2 : 2 ≤ m := by
    have : (4 : ℚ) ≤ 2 * (m : ℚ) := hm ▸ hge
    exact_mod_cast (show (2 : ℚ) ≤ (m : ℚ) by linarith)
  have hmu_nat : ∃ M : ℕ, 2 ≤ M ∧
      2 * p * M = ∑ i : Fin fibres.length, k i * r i * (p - r i) := by
    refine ⟨m.toNat, by omega, ?_⟩
    have hm_nat : (m.toNat : ℚ) = (m : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ m)
    have hQ : 2 * (p : ℚ) * (m.toNat : ℚ) =
        ∑ i : Fin fibres.length, (k i : ℚ) * (r i : ℚ) * ((p : ℚ) - (r i : ℚ)) := by
      calc
        2 * (p : ℚ) * (m.toNat : ℚ) = (p : ℚ) * (2 * (m : ℚ)) := by rw [hm_nat]; ring
        _ = (p : ℚ) * ∑ i : Fin fibres.length, primeTorsionLocalWeight p fibres[i] (b i) := by
          rw [← hm]
        _ = ∑ i : Fin fibres.length, (p : ℚ) * primeTorsionLocalWeight p fibres[i] (b i) :=
          Finset.mul_sum _ _ _
        _ = ∑ i : Fin fibres.length, (k i : ℚ) * (r i : ℚ) * ((p : ℚ) - (r i : ℚ)) :=
          Finset.sum_congr rfl fun i _ ↦ hpeq i
    have hcast : ∀ i : Fin fibres.length,
        ((k i * r i * (p - r i) : ℕ) : ℚ) = (k i : ℚ) * (r i : ℚ) * ((p : ℚ) - (r i : ℚ)) :=
      fun i ↦ by simp [Nat.cast_sub (hrlt i).le]
    simp_rw [← hcast] at hQ
    exact_mod_cast hQ
  obtain ⟨M, hM2, hM_eq⟩ := hmu_nat
  obtain ⟨K, hK_def⟩ : ∃ K, ∑ i : Fin fibres.length, k i = K := ⟨_, rfl⟩
  rw [hK_def] at hK
  have hK_le : K ≤ 2 := by
    by_contra hK3; have : 33 ≤ K * p := by nlinarith
    omega
  interval_cases K
  · have hk0 : ∀ i : Fin fibres.length, k i = 0 :=
      fun i ↦ (Finset.sum_eq_zero_iff.mp hK_def) i (Finset.mem_univ i)
    simp only [hk0, zero_mul, Finset.sum_const_zero] at hM_eq
    exact (Nat.mul_pos (Nat.mul_pos two_pos hp.pos) (by omega)).ne' hM_eq
  · have hne : ∃ i ∈ Finset.univ, k i ≠ 0 := by
      by_contra hall; push Not at hall; have := Finset.sum_eq_zero hall; omega
    obtain ⟨i₀, hi₀m, hi₀0⟩ := hne
    have hsplit := Finset.add_sum_erase Finset.univ k hi₀m
    rw [hK_def] at hsplit
    have hi₀1 : k i₀ = 1 := by omega
    have herase : ∑ x ∈ Finset.univ.erase i₀, k x = 0 := by omega
    have hsum1 : ∑ i : Fin fibres.length, k i * r i * (p - r i) = r i₀ * (p - r i₀) := by
      rw [Finset.sum_eq_single i₀ (fun j hj hjne ↦ ?_) (by simp)]
      · simp [hi₀1]
      · simp [(Finset.sum_eq_zero_iff.mp herase) j (Finset.mem_erase.mpr ⟨hjne, hj⟩)]
    exact false_of_prime_dvd_rem_mul_sub hp (hrlt i₀) (c := 2 * M) (by omega)
      (by linarith [hM_eq.trans hsum1])
  · have hp_eq_11 : p = 11 := by
      have : p ≤ 12 := by omega
      interval_cases p <;> first | rfl | exact absurd hp (by decide)
    subst hp_eq_11
    by_cases hex2 : ∃ i₀ : Fin fibres.length, k i₀ = 2
    · obtain ⟨i₀, hi₀2⟩ := hex2
      have hsplit := Finset.add_sum_erase Finset.univ k (Finset.mem_univ i₀)
      rw [hK_def] at hsplit
      have herase : ∑ x ∈ Finset.univ.erase i₀, k x = 0 := by omega
      have hsum2 :
          ∑ i : Fin fibres.length, k i * r i * (11 - r i) = 2 * (r i₀ * (11 - r i₀)) := by
        rw [Finset.sum_eq_single i₀ (fun j hj hjne ↦ ?_) (by simp)]
        · rw [hi₀2]; ring
        · simp [(Finset.sum_eq_zero_iff.mp herase) j (Finset.mem_erase.mpr ⟨hjne, hj⟩)]
      exact false_of_prime_dvd_rem_mul_sub hp (hrlt i₀) (c := M) (by omega)
        (by linarith [hM_eq.trans hsum2])
    · push Not at hex2
      have hne1 : ∃ i₁ ∈ Finset.univ, k i₁ ≠ 0 := by
        by_contra hall; push Not at hall; have := Finset.sum_eq_zero hall; omega
      obtain ⟨i₁, hi₁m, hi₁0⟩ := hne1
      have hsplit1 := Finset.add_sum_erase Finset.univ k hi₁m
      rw [hK_def] at hsplit1
      have hi₁1 : k i₁ = 1 := by have := hex2 i₁; omega
      have hne2 : ∃ i₂ ∈ Finset.univ.erase i₁, k i₂ ≠ 0 := by
        by_contra hall; push Not at hall; have := Finset.sum_eq_zero hall; omega
      obtain ⟨i₂, hi₂m, hi₂0⟩ := hne2
      have hsplit2 := Finset.add_sum_erase (Finset.univ.erase i₁) k hi₂m
      have hi₂1 : k i₂ = 1 := by omega
      have herase2 : ∑ x ∈ (Finset.univ.erase i₁).erase i₂, k x = 0 := by omega
      have hsum11 : ∑ i : Fin fibres.length, k i * r i * (11 - r i) =
          r i₁ * (11 - r i₁) + r i₂ * (11 - r i₂) := by
        rw [← Finset.add_sum_erase Finset.univ _ hi₁m,
          ← Finset.add_sum_erase (Finset.univ.erase i₁) _ hi₂m]
        have hzero : ∑ x ∈ (Finset.univ.erase i₁).erase i₂, k x * r x * (11 - r x) = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by simp [(Finset.sum_eq_zero_iff.mp herase2) x hx]
        rw [hzero, hi₁1, hi₂1]; ring
      rw [hsum11] at hM_eq
      have hbound : ∀ t < 11, t * (11 - t) ≤ 30 := fun t ht ↦ by interval_cases t <;> omega
      have hb1 := hbound (r i₁) (hrlt i₁)
      have hb2 := hbound (r i₂) (hrlt i₂)
      have hM_eq2 : M = 2 := by omega
      subst hM_eq2
      exact not_sum_two_rem_eq_44 ⟨⟨r i₁, hrlt i₁⟩, ⟨r i₂, hrlt i₂⟩, hM_eq.symm⟩

/-- **Exclusion of prime torsion $p \ge 11$ on elliptic K3 configurations**: no Kodaira fibre list
with $e(\mathcal{F}) \le 24$ admits an order-$p$ local label assignment of even-integer total weight
$\mu \ge 4$ for any prime $p \ge 11$. -/
theorem not_k3_prime_torsion_of_eleven_le {p : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (fibres : List ReductionSymbol) (b : Fin fibres.length → ℕ)
    (heul : totalEulerNumber (↑fibres : Multiset ReductionSymbol) ≤ 24) :
    ¬ (4 ≤ ∑ i : Fin fibres.length, primeTorsionLocalWeight p fibres[i] (b i) ∧
      ∃ m : ℤ,
        ∑ i : Fin fibres.length, primeTorsionLocalWeight p fibres[i] (b i) = 2 * (m : ℚ)) := by
  rintro ⟨hge, heven⟩
  rcases prime_mem_two_three_five_seven_of_k3_torsion hp fibres b heul hge heven with
    rfl | rfl | rfl | rfl <;> omega
end PrimeTorsion

section SemistableWitnesses
/-- Semistable K3 fibre configuration $8\,\mathrm{I}_2 + 8\,\mathrm{I}_1$ realizing $2$-torsion. -/
@[expose] def k3PrimeTorsion2Fibres : Multiset ReductionSymbol :=
  Multiset.replicate 8 (.I 2) + Multiset.replicate 8 (.I 1)

/-- Unfolding identity for `k3PrimeTorsion2Fibres`. -/
theorem k3PrimeTorsion2Fibres_def :
    k3PrimeTorsion2Fibres = Multiset.replicate 8 (.I 2) + Multiset.replicate 8 (.I 1) := rfl

/-- The total Euler number of $8\,\mathrm{I}_2 + 8\,\mathrm{I}_1$ is $24$. -/
@[simp, grind =] theorem totalEulerNumber_k3PrimeTorsion2Fibres :
    totalEulerNumber k3PrimeTorsion2Fibres = 24 := by simp [k3PrimeTorsion2Fibres]

/-- The total root-lattice rank of $8\,\mathrm{I}_2 + 8\,\mathrm{I}_1$ is $8$. -/
@[simp, grind =] theorem totalRootLatticeRank_k3PrimeTorsion2Fibres :
    totalRootLatticeRank k3PrimeTorsion2Fibres = 8 := by simp [k3PrimeTorsion2Fibres]

/-- The total root determinant of $8\,\mathrm{I}_2 + 8\,\mathrm{I}_1$ is $256 = 2^8$. -/
@[simp, grind =] theorem totalRootDeterminant_k3PrimeTorsion2Fibres :
    totalRootDeterminant k3PrimeTorsion2Fibres = 256 := by simp [k3PrimeTorsion2Fibres]

/-- $8\,\mathrm{I}_2 + 8\,\mathrm{I}_1$ is an elliptic K3 configuration ($e = 24, r = 8$). -/
theorem isK3SurfaceConfig_k3PrimeTorsion2Fibres : IsK3SurfaceConfig k3PrimeTorsion2Fibres := by
  simp

/-- Semistable K3 fibre configuration $6\,\mathrm{I}_3 + 6\,\mathrm{I}_1$ realizing $3$-torsion. -/
@[expose] def k3PrimeTorsion3Fibres : Multiset ReductionSymbol :=
  Multiset.replicate 6 (.I 3) + Multiset.replicate 6 (.I 1)

/-- Unfolding identity for `k3PrimeTorsion3Fibres`. -/
theorem k3PrimeTorsion3Fibres_def :
    k3PrimeTorsion3Fibres = Multiset.replicate 6 (.I 3) + Multiset.replicate 6 (.I 1) := rfl

/-- The total Euler number of $6\,\mathrm{I}_3 + 6\,\mathrm{I}_1$ is $24$. -/
@[simp, grind =] theorem totalEulerNumber_k3PrimeTorsion3Fibres :
    totalEulerNumber k3PrimeTorsion3Fibres = 24 := by simp [k3PrimeTorsion3Fibres]

/-- The total root-lattice rank of $6\,\mathrm{I}_3 + 6\,\mathrm{I}_1$ is $12$. -/
@[simp, grind =] theorem totalRootLatticeRank_k3PrimeTorsion3Fibres :
    totalRootLatticeRank k3PrimeTorsion3Fibres = 12 := by simp [k3PrimeTorsion3Fibres]

/-- The total root determinant of $6\,\mathrm{I}_3 + 6\,\mathrm{I}_1$ is $729 = 3^6$. -/
@[simp, grind =] theorem totalRootDeterminant_k3PrimeTorsion3Fibres :
    totalRootDeterminant k3PrimeTorsion3Fibres = 729 := by simp [k3PrimeTorsion3Fibres]

/-- $6\,\mathrm{I}_3 + 6\,\mathrm{I}_1$ is an elliptic K3 configuration ($e = 24, r = 12$). -/
theorem isK3SurfaceConfig_k3PrimeTorsion3Fibres : IsK3SurfaceConfig k3PrimeTorsion3Fibres := by
  simp

/-- Semistable K3 fibre configuration $4\,\mathrm{I}_5 + 4\,\mathrm{I}_1$ realizing $5$-torsion. -/
@[expose] def k3PrimeTorsion5Fibres : Multiset ReductionSymbol :=
  Multiset.replicate 4 (.I 5) + Multiset.replicate 4 (.I 1)

/-- Unfolding identity for `k3PrimeTorsion5Fibres`. -/
theorem k3PrimeTorsion5Fibres_def :
    k3PrimeTorsion5Fibres = Multiset.replicate 4 (.I 5) + Multiset.replicate 4 (.I 1) := rfl

/-- The total Euler number of $4\,\mathrm{I}_5 + 4\,\mathrm{I}_1$ is $24$. -/
@[simp, grind =] theorem totalEulerNumber_k3PrimeTorsion5Fibres :
    totalEulerNumber k3PrimeTorsion5Fibres = 24 := by simp [k3PrimeTorsion5Fibres]

/-- The total root-lattice rank of $4\,\mathrm{I}_5 + 4\,\mathrm{I}_1$ is $16$. -/
@[simp, grind =] theorem totalRootLatticeRank_k3PrimeTorsion5Fibres :
    totalRootLatticeRank k3PrimeTorsion5Fibres = 16 := by simp [k3PrimeTorsion5Fibres]

/-- The total root determinant of $4\,\mathrm{I}_5 + 4\,\mathrm{I}_1$ is $625 = 5^4$. -/
@[simp, grind =] theorem totalRootDeterminant_k3PrimeTorsion5Fibres :
    totalRootDeterminant k3PrimeTorsion5Fibres = 625 := by simp [k3PrimeTorsion5Fibres]

/-- $4\,\mathrm{I}_5 + 4\,\mathrm{I}_1$ is an elliptic K3 configuration ($e = 24, r = 16$). -/
theorem isK3SurfaceConfig_k3PrimeTorsion5Fibres : IsK3SurfaceConfig k3PrimeTorsion5Fibres := by
  simp

/-- Semistable K3 fibre configuration $3\,\mathrm{I}_7 + 3\,\mathrm{I}_1$ realizing $7$-torsion. -/
@[expose] def k3PrimeTorsion7Fibres : Multiset ReductionSymbol :=
  Multiset.replicate 3 (.I 7) + Multiset.replicate 3 (.I 1)

/-- Unfolding identity for `k3PrimeTorsion7Fibres`. -/
theorem k3PrimeTorsion7Fibres_def :
    k3PrimeTorsion7Fibres = Multiset.replicate 3 (.I 7) + Multiset.replicate 3 (.I 1) := rfl

/-- The total Euler number of $3\,\mathrm{I}_7 + 3\,\mathrm{I}_1$ is $24$. -/
@[simp, grind =] theorem totalEulerNumber_k3PrimeTorsion7Fibres :
    totalEulerNumber k3PrimeTorsion7Fibres = 24 := by simp [k3PrimeTorsion7Fibres]

/-- The total root-lattice rank of $3\,\mathrm{I}_7 + 3\,\mathrm{I}_1$ is $18$. -/
@[simp, grind =] theorem totalRootLatticeRank_k3PrimeTorsion7Fibres :
    totalRootLatticeRank k3PrimeTorsion7Fibres = 18 := by simp [k3PrimeTorsion7Fibres]

/-- The total root determinant of $3\,\mathrm{I}_7 + 3\,\mathrm{I}_1$ is $343 = 7^3$. -/
@[simp, grind =] theorem totalRootDeterminant_k3PrimeTorsion7Fibres :
    totalRootDeterminant k3PrimeTorsion7Fibres = 343 := by simp [k3PrimeTorsion7Fibres]

/-- $3\,\mathrm{I}_7 + 3\,\mathrm{I}_1$ is an elliptic K3 configuration ($e = 24, r = 18$). -/
theorem isK3SurfaceConfig_k3PrimeTorsion7Fibres : IsK3SurfaceConfig k3PrimeTorsion7Fibres := by
  simp
end SemistableWitnesses
end ReductionSymbol

namespace DynkinType
open TauCeti.DynkinType TauCeti.IntegralLattice
section ExplicitPrimeGlueCodes
private lemma glueLabelEquiv_A_zsmul (n : ℕ) (ht : (A n).IsSimplyLaced)
    (a : Fin (n + 1)) (z : ℤ) :
    z • (A n).glueLabelEquiv ht a =
      (A n).glueLabelEquiv ht
        ⟨((z * (a.val : ℤ)) % ((n + 1 : ℕ) : ℤ)).toNat, by
          have h1 : (z * (a.val : ℤ)) % ((n + 1 : ℕ) : ℤ) < ((n + 1 : ℕ) : ℤ) :=
            Int.emod_lt_of_pos _ (by positivity)
          exact (Int.toNat_lt (Int.emod_nonneg _ (by positivity))).mpr h1⟩ := by
  let x : ZMod (n + 1) := (a.val : ZMod (n + 1))
  let m : ℕ := ((z * (a.val : ℤ)) % ((n + 1 : ℕ) : ℤ)).toNat
  have hnn : 0 ≤ (z * (a.val : ℤ)) % ((n + 1 : ℕ) : ℤ) := Int.emod_nonneg _ (by positivity)
  have hm_int : (m : ℤ) = (z * (a.val : ℤ)) % ((n + 1 : ℕ) : ℤ) := Int.toNat_of_nonneg hnn
  have hm_lt : m < n + 1 := (Int.toNat_lt hnn).mpr (Int.emod_lt_of_pos _ (by positivity))
  have hzmod : z • x = (m : ZMod (n + 1)) := by
    calc
      z • x = ((z * (a.val : ℤ) : ℤ) : ZMod (n + 1)) := by
        rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
      _ = (((z * (a.val : ℤ)) % ((n + 1 : ℕ) : ℤ) : ℤ) : ZMod (n + 1)) := by rw [ZMod.intCast_mod]
      _ = ((m : ℤ) : ZMod (n + 1)) := by rw [hm_int]
      _ = (m : ZMod (n + 1)) := Int.cast_natCast m
  exact (congrArg (z • ·) (glueLabelEquiv_A n ht a)).trans
    (hzmod.trans (glueLabelEquiv_A n ht ⟨m, hm_lt⟩).symm)

private lemma glueMinimum_A_zsmul_glueLabelEquiv (n : ℕ) (ht : (A n).IsSimplyLaced)
    (a : Fin (n + 1)) (z : ℤ) :
    (A n).glueMinimum ht (z • (A n).glueLabelEquiv ht a) =
      (((z * (a.val : ℤ)) % ((n + 1 : ℕ) : ℤ)).toNat : ℚ) *
        (n + 1 - (((z * (a.val : ℤ)) % ((n + 1 : ℕ) : ℤ)).toNat : ℚ)) / (n + 1) := by
  rw [glueLabelEquiv_A_zsmul, glueMinimum_glueLabelEquiv, glueLabelMinimum_A]

private lemma zsmul_glueLabelEquiv_A_eq_zero_iff (n : ℕ) (ht : (A n).IsSimplyLaced)
    (a : Fin (n + 1)) (z : ℤ) :
    z • (A n).glueLabelEquiv ht a = 0 ↔ (z * (a.val : ℤ)) % ((n + 1 : ℕ) : ℤ) = 0 := by
  rw [glueLabelEquiv_A_zsmul, ← glueLabelEquiv_zero (A n) ht, Equiv.apply_eq_iff_eq, Fin.ext_iff]
  dsimp only
  have hnn : 0 ≤ (z * (a.val : ℤ)) % ((n + 1 : ℕ) : ℤ) := Int.emod_nonneg _ (by positivity)
  exact ⟨fun h ↦ by omega, fun h ↦ by rw [h]; rfl⟩

private lemma isK3TorsionGlueCode_zmultiples_typeA {ι : Type*} [Fintype ι] {n : ℕ}
    (hn : 1 ≤ n) (hrank : Fintype.card ι * n ≤ 18) (c : ι → Fin (n + 1))
    (hsum : ∀ z : ℤ,
      ∑ i : ι, (A n).glueMinimum (isSimplyLaced_A n)
        ((z • fun j ↦ (A n).glueLabelEquiv (isSimplyLaced_A n) (c j)) i) =
        if z % ((n + 1 : ℕ) : ℤ) = 0 then 0 else 4) :
    IsK3TorsionGlueCode (fun _ : ι ↦ A n) (fun _ ↦ isSimplyLaced_A n)
      (AddSubgroup.zmultiples (fun j ↦ (A n).glueLabelEquiv (isSimplyLaced_A n) (c j))) := by
  set w : FiniteQuadraticModule.pi fun _ : ι ↦ (A n).glueAlphabet (isSimplyLaced_A n) :=
    fun j ↦ (A n).glueLabelEquiv (isSimplyLaced_A n) (c j)
  have hw4 : ∑ i : ι, (A n).glueMinimum (isSimplyLaced_A n) (w i) = 4 := by
    have h1 := hsum 1
    have hmod : (1 : ℤ) % ((n + 1 : ℕ) : ℤ) ≠ 0 :=
      (Int.emod_eq_of_lt zero_le_one (by omega)).trans_ne one_ne_zero
    rw [one_zsmul, ite_eq_right_iff.mpr fun h ↦ absurd h hmod] at h1; exact h1
  refine ⟨?_, ?_, by simpa [Finset.sum_const, Finset.card_univ, smul_eq_mul] using hrank⟩
  · rw [FiniteQuadraticModule.isIsotropic_zmultiples_iff, FiniteQuadraticModule.isIsotropicElem_def,
      quadratic_pi_glueAlphabet_eq_sum_glueMinimum_div_two (fun _ : ι ↦ A n) _ w, hw4]
    exact (AddCircle.coe_eq_zero_iff_mem_one _).mpr (Submodule.mem_one.mpr ⟨2, by norm_num⟩)
  · intro u hu hu0
    obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hu
    have hz : z % ((n + 1 : ℕ) : ℤ) ≠ 0 := fun h0 ↦ hu0 <| by
      ext i; rw [Pi.smul_apply, Pi.zero_apply]
      refine (zsmul_glueLabelEquiv_A_eq_zero_iff n (isSimplyLaced_A n) (c i) z).mpr ?_
      rw [Int.mul_emod, h0, zero_mul, Int.zero_emod]
    rw [hsum z, ite_eq_right_iff.mpr fun h ↦ absurd h hz]

/-- Order-$2$ glue word $(1^8) \in (\mathbb{Z}/2)^8$ on $A_1^{\oplus 8}$. -/
@[expose] noncomputable def k3Prime2Word :
    FiniteQuadraticModule.pi fun _ : Fin 8 ↦ (A 1).glueAlphabet (isSimplyLaced_A 1) :=
  fun _ ↦ (A 1).glueLabelEquiv (isSimplyLaced_A 1) 1

/-- Unfolding identity for `k3Prime2Word`. -/
theorem k3Prime2Word_def :
    k3Prime2Word = fun _ : Fin 8 ↦ (A 1).glueLabelEquiv (isSimplyLaced_A 1) 1 := rfl

/-- Cyclic subgroup $\langle (1^8) \rangle \subseteq A_{A_1}^{\oplus 8}$ realizing $2$-torsion. -/
@[expose] noncomputable def k3Prime2GlueCode :
    AddSubgroup (FiniteQuadraticModule.pi fun _ : Fin 8 ↦
      (A 1).glueAlphabet (isSimplyLaced_A 1)) := AddSubgroup.zmultiples k3Prime2Word

/-- Unfolding identity for `k3Prime2GlueCode`. -/
theorem k3Prime2GlueCode_def : k3Prime2GlueCode = AddSubgroup.zmultiples k3Prime2Word := rfl

private lemma sum_glueMinimum_zsmul_k3Prime2Word (z : ℤ) :
    ∑ i : Fin 8, (A 1).glueMinimum (isSimplyLaced_A 1) ((z • k3Prime2Word) i) =
      if z % ((1 + 1 : ℕ) : ℤ) = 0 then 0 else 4 := by
  have hterm : ∀ i : Fin 8, (A 1).glueMinimum (isSimplyLaced_A 1) ((z • k3Prime2Word) i) =
      (((z % 2).toNat : ℚ) * ((1 : ℕ) + 1 - ((z % 2).toNat : ℚ)) / ((1 : ℕ) + 1)) := fun i ↦ by
    rw [Pi.smul_apply, k3Prime2Word, glueMinimum_A_zsmul_glueLabelEquiv]
    have h1 : ((1 : Fin 2).val : ℤ) = 1 := rfl; have h2 : ((1 + 1 : ℕ) : ℤ) = 2 := rfl
    rw [h1, mul_one, h2]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set r := z % 2
  have hr_nn : 0 ≤ r := Int.emod_nonneg z (by norm_num)
  have hr_lt : r < 2 := Int.emod_lt_of_pos z (by norm_num)
  rw [show z % ((1 + 1 : ℕ) : ℤ) = r from rfl]; interval_cases r <;> norm_num

/-- The total coset minimum of `k3Prime2Word` on $A_1^{\oplus 8}$ is $4$. -/
@[simp, grind =] theorem sum_glueMinimum_k3Prime2Word :
    ∑ i : Fin 8, (A 1).glueMinimum (isSimplyLaced_A 1) (k3Prime2Word i) = 4 := by
  simpa using sum_glueMinimum_zsmul_k3Prime2Word 1

/-- `k3Prime2GlueCode` on $A_1^{\oplus 8}$ is a K3 torsion glue code ($\mathrm{rank} = 8$). -/
theorem isK3TorsionGlueCode_k3Prime2GlueCode :
    IsK3TorsionGlueCode (fun _ : Fin 8 ↦ A 1) (fun _ ↦ isSimplyLaced_A 1) k3Prime2GlueCode :=
  isK3TorsionGlueCode_zmultiples_typeA le_rfl (by decide) (fun _ ↦ 1)
    sum_glueMinimum_zsmul_k3Prime2Word

/-- Order-$3$ glue word $(1^6) \in (\mathbb{Z}/3)^6$ on $A_2^{\oplus 6}$. -/
@[expose] noncomputable def k3Prime3Word :
    FiniteQuadraticModule.pi fun _ : Fin 6 ↦ (A 2).glueAlphabet (isSimplyLaced_A 2) :=
  fun _ ↦ (A 2).glueLabelEquiv (isSimplyLaced_A 2) 1

/-- Unfolding identity for `k3Prime3Word`. -/
theorem k3Prime3Word_def :
    k3Prime3Word = fun _ : Fin 6 ↦ (A 2).glueLabelEquiv (isSimplyLaced_A 2) 1 := rfl

/-- Cyclic subgroup $\langle (1^6) \rangle \subseteq A_{A_2}^{\oplus 6}$ realizing $3$-torsion. -/
@[expose] noncomputable def k3Prime3GlueCode :
    AddSubgroup (FiniteQuadraticModule.pi fun _ : Fin 6 ↦
      (A 2).glueAlphabet (isSimplyLaced_A 2)) := AddSubgroup.zmultiples k3Prime3Word

/-- Unfolding identity for `k3Prime3GlueCode`. -/
theorem k3Prime3GlueCode_def : k3Prime3GlueCode = AddSubgroup.zmultiples k3Prime3Word := rfl

private lemma sum_glueMinimum_zsmul_k3Prime3Word (z : ℤ) :
    ∑ i : Fin 6, (A 2).glueMinimum (isSimplyLaced_A 2) ((z • k3Prime3Word) i) =
      if z % ((2 + 1 : ℕ) : ℤ) = 0 then 0 else 4 := by
  have hterm : ∀ i : Fin 6, (A 2).glueMinimum (isSimplyLaced_A 2) ((z • k3Prime3Word) i) =
      (((z % 3).toNat : ℚ) * ((2 : ℕ) + 1 - ((z % 3).toNat : ℚ)) / ((2 : ℕ) + 1)) := fun i ↦ by
    rw [Pi.smul_apply, k3Prime3Word, glueMinimum_A_zsmul_glueLabelEquiv]
    have h1 : ((1 : Fin 3).val : ℤ) = 1 := rfl; have h3 : ((2 + 1 : ℕ) : ℤ) = 3 := rfl
    rw [h1, mul_one, h3]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  set r := z % 3
  have hr_nn : 0 ≤ r := Int.emod_nonneg z (by norm_num)
  have hr_lt : r < 3 := Int.emod_lt_of_pos z (by norm_num)
  rw [show z % ((2 + 1 : ℕ) : ℤ) = r from rfl]; interval_cases r <;> norm_num

/-- The total coset minimum of `k3Prime3Word` on $A_2^{\oplus 6}$ is $4$. -/
@[simp, grind =] theorem sum_glueMinimum_k3Prime3Word :
    ∑ i : Fin 6, (A 2).glueMinimum (isSimplyLaced_A 2) (k3Prime3Word i) = 4 := by
  simpa using sum_glueMinimum_zsmul_k3Prime3Word 1

/-- `k3Prime3GlueCode` on $A_2^{\oplus 6}$ is a K3 torsion glue code ($\mathrm{rank} = 12$). -/
theorem isK3TorsionGlueCode_k3Prime3GlueCode :
    IsK3TorsionGlueCode (fun _ : Fin 6 ↦ A 2) (fun _ ↦ isSimplyLaced_A 2) k3Prime3GlueCode :=
  isK3TorsionGlueCode_zmultiples_typeA (by omega) (by decide) (fun _ ↦ 1)
    sum_glueMinimum_zsmul_k3Prime3Word

/-- Order-$5$ glue word $(1, 1, 2, 2) \in (\mathbb{Z}/5)^4$ on $A_4^{\oplus 4}$. -/
@[expose] noncomputable def k3Prime5Word :
    FiniteQuadraticModule.pi fun _ : Fin 4 ↦ (A 4).glueAlphabet (isSimplyLaced_A 4) :=
  fun i ↦ (A 4).glueLabelEquiv (isSimplyLaced_A 4) (![1, 1, 2, 2] i)

/-- Unfolding identity for `k3Prime5Word`. -/
theorem k3Prime5Word_def :
    k3Prime5Word = fun i : Fin 4 ↦ (A 4).glueLabelEquiv (isSimplyLaced_A 4) (![1, 1, 2, 2] i) :=
  rfl

/-- Cyclic subgroup $\langle (1, 1, 2, 2) \rangle \subseteq A_{A_4}^{\oplus 4}$ realizing
$5$-torsion. -/
@[expose] noncomputable def k3Prime5GlueCode :
    AddSubgroup (FiniteQuadraticModule.pi fun _ : Fin 4 ↦
      (A 4).glueAlphabet (isSimplyLaced_A 4)) := AddSubgroup.zmultiples k3Prime5Word

/-- Unfolding identity for `k3Prime5GlueCode`. -/
theorem k3Prime5GlueCode_def : k3Prime5GlueCode = AddSubgroup.zmultiples k3Prime5Word := rfl

private lemma sum_glueMinimum_zsmul_k3Prime5Word (z : ℤ) :
    ∑ i : Fin 4, (A 4).glueMinimum (isSimplyLaced_A 4) ((z • k3Prime5Word) i) =
      if z % ((4 + 1 : ℕ) : ℤ) = 0 then 0 else 4 := by
  rw [Fin.sum_univ_four]; simp only [Pi.smul_apply, k3Prime5Word]
  rw [glueMinimum_A_zsmul_glueLabelEquiv, glueMinimum_A_zsmul_glueLabelEquiv,
    glueMinimum_A_zsmul_glueLabelEquiv, glueMinimum_A_zsmul_glueLabelEquiv]
  have h0 : (![(1 : Fin 5), 1, 2, 2] 0).val = 1 := rfl
  have h1 : (![(1 : Fin 5), 1, 2, 2] 1).val = 1 := rfl
  have h2 : (![(1 : Fin 5), 1, 2, 2] 2).val = 2 := rfl
  have h3 : (![(1 : Fin 5), 1, 2, 2] 3).val = 2 := rfl
  rw [h0, h1, h2, h3]
  set r := z % 5
  have hr_nn : 0 ≤ r := Int.emod_nonneg z (by norm_num)
  have hr_lt : r < 5 := Int.emod_lt_of_pos z (by norm_num)
  rw [show (z * ((1 : ℕ) : ℤ)) % ((4 + 1 : ℕ) : ℤ) = r by simp [r],
    show (z * ((2 : ℕ) : ℤ)) % ((4 + 1 : ℕ) : ℤ) = (r * 2) % 5 from Int.mul_emod z 2 5,
    show z % ((4 + 1 : ℕ) : ℤ) = r from rfl]
  interval_cases r <;> norm_num

/-- The total coset minimum of `k3Prime5Word` on $A_4^{\oplus 4}$ is $4$. -/
@[simp, grind =] theorem sum_glueMinimum_k3Prime5Word :
    ∑ i : Fin 4, (A 4).glueMinimum (isSimplyLaced_A 4) (k3Prime5Word i) = 4 := by
  simpa using sum_glueMinimum_zsmul_k3Prime5Word 1

/-- `k3Prime5GlueCode` on $A_4^{\oplus 4}$ is a K3 torsion glue code ($\mathrm{rank} = 16$). -/
theorem isK3TorsionGlueCode_k3Prime5GlueCode :
    IsK3TorsionGlueCode (fun _ : Fin 4 ↦ A 4) (fun _ ↦ isSimplyLaced_A 4) k3Prime5GlueCode :=
  isK3TorsionGlueCode_zmultiples_typeA (by omega) (by decide) ![1, 1, 2, 2]
    sum_glueMinimum_zsmul_k3Prime5Word

/-- Order-$7$ glue word $(1, 2, 3) \in (\mathbb{Z}/7)^3$ on $A_6^{\oplus 3}$. -/
@[expose] noncomputable def k3Prime7Word :
    FiniteQuadraticModule.pi fun _ : Fin 3 ↦ (A 6).glueAlphabet (isSimplyLaced_A 6) :=
  fun i ↦ (A 6).glueLabelEquiv (isSimplyLaced_A 6) (![1, 2, 3] i)

/-- Unfolding identity for `k3Prime7Word`. -/
theorem k3Prime7Word_def :
    k3Prime7Word = fun i : Fin 3 ↦ (A 6).glueLabelEquiv (isSimplyLaced_A 6) (![1, 2, 3] i) := rfl

/-- Cyclic subgroup $\langle (1, 2, 3) \rangle \subseteq A_{A_6}^{\oplus 3}$ realizing $7$-torsion
(extremal rank $18$). -/
@[expose] noncomputable def k3Prime7GlueCode :
    AddSubgroup (FiniteQuadraticModule.pi fun _ : Fin 3 ↦
      (A 6).glueAlphabet (isSimplyLaced_A 6)) := AddSubgroup.zmultiples k3Prime7Word

/-- Unfolding identity for `k3Prime7GlueCode`. -/
theorem k3Prime7GlueCode_def : k3Prime7GlueCode = AddSubgroup.zmultiples k3Prime7Word := rfl

private lemma sum_glueMinimum_zsmul_k3Prime7Word (z : ℤ) :
    ∑ i : Fin 3, (A 6).glueMinimum (isSimplyLaced_A 6) ((z • k3Prime7Word) i) =
      if z % ((6 + 1 : ℕ) : ℤ) = 0 then 0 else 4 := by
  rw [Fin.sum_univ_three]; simp only [Pi.smul_apply, k3Prime7Word]
  rw [glueMinimum_A_zsmul_glueLabelEquiv, glueMinimum_A_zsmul_glueLabelEquiv,
    glueMinimum_A_zsmul_glueLabelEquiv]
  have h0 : (![(1 : Fin 7), 2, 3] 0).val = 1 := rfl
  have h1 : (![(1 : Fin 7), 2, 3] 1).val = 2 := rfl
  have h2 : (![(1 : Fin 7), 2, 3] 2).val = 3 := rfl
  rw [h0, h1, h2]
  set r := z % 7
  have hr_nn : 0 ≤ r := Int.emod_nonneg z (by norm_num)
  have hr_lt : r < 7 := Int.emod_lt_of_pos z (by norm_num)
  rw [show (z * ((1 : ℕ) : ℤ)) % ((6 + 1 : ℕ) : ℤ) = r by simp [r],
    show (z * ((2 : ℕ) : ℤ)) % ((6 + 1 : ℕ) : ℤ) = (r * 2) % 7 from Int.mul_emod z 2 7,
    show (z * ((3 : ℕ) : ℤ)) % ((6 + 1 : ℕ) : ℤ) = (r * 3) % 7 from Int.mul_emod z 3 7,
    show z % ((6 + 1 : ℕ) : ℤ) = r from rfl]
  interval_cases r <;> norm_num

/-- The total coset minimum of `k3Prime7Word` on $A_6^{\oplus 3}$ is $4$. -/
@[simp, grind =] theorem sum_glueMinimum_k3Prime7Word :
    ∑ i : Fin 3, (A 6).glueMinimum (isSimplyLaced_A 6) (k3Prime7Word i) = 4 := by
  simpa using sum_glueMinimum_zsmul_k3Prime7Word 1

/-- `k3Prime7GlueCode` on $A_6^{\oplus 3}$ is a K3 torsion glue code ($\mathrm{rank} = 18$). -/
theorem isK3TorsionGlueCode_k3Prime7GlueCode :
    IsK3TorsionGlueCode (fun _ : Fin 3 ↦ A 6) (fun _ ↦ isSimplyLaced_A 6) k3Prime7GlueCode :=
  isK3TorsionGlueCode_zmultiples_typeA (by omega) (by decide) ![1, 2, 3]
    sum_glueMinimum_zsmul_k3Prime7Word

/-- **Nontrivial positive witness for `IsK3TorsionGlueCode`**: on the `[Nontrivial]` glue-word
module of $A_1^{\oplus 8}$, `k3Prime2GlueCode` is a nonzero subgroup satisfying
`IsK3TorsionGlueCode`. -/
theorem exists_nontrivial_isK3TorsionGlueCode :
    ∃ H : AddSubgroup (FiniteQuadraticModule.pi fun _ : Fin 8 ↦
      (A 1).glueAlphabet (isSimplyLaced_A 1)),
      H ≠ ⊥ ∧ IsK3TorsionGlueCode (fun _ : Fin 8 ↦ A 1) (fun _ ↦ isSimplyLaced_A 1) H := by
  refine ⟨k3Prime2GlueCode, fun hbot ↦ ?_, isK3TorsionGlueCode_k3Prime2GlueCode⟩
  exact ne_zero_of_sum_glueMinimum_eq_four (fun _ : Fin 8 ↦ A 1) (fun _ ↦ isSimplyLaced_A 1)
    sum_glueMinimum_k3Prime2Word
    (AddSubgroup.mem_bot.mp (hbot ▸ AddSubgroup.mem_zmultiples k3Prime2Word))

/-- **Nontrivial negative witness for `IsK3TorsionGlueCode`**: on the `[Nontrivial]` glue-word
module of $A_1^{\oplus 8}$, the full subgroup `⊤` fails `IsK3TorsionGlueCode`. -/
theorem exists_not_isK3TorsionGlueCode :
    ∃ H : AddSubgroup (FiniteQuadraticModule.pi fun _ : Fin 8 ↦
      (A 1).glueAlphabet (isSimplyLaced_A 1)),
      ¬ IsK3TorsionGlueCode (fun _ : Fin 8 ↦ A 1) (fun _ ↦ isSimplyLaced_A 1) H := by
  refine ⟨⊤, fun hK3 ↦ ?_⟩
  classical
  let w : FiniteQuadraticModule.pi fun _ : Fin 8 ↦ (A 1).glueAlphabet (isSimplyLaced_A 1) :=
    Pi.single (0 : Fin 8) ((A 1).glueLabelEquiv (isSimplyLaced_A 1) 1)
  have hw_ne : w ≠ 0 := fun h0 ↦ by
    have happ : w 0 = 0 := congrFun h0 0
    simp only [w, Pi.single_eq_same, ← glueLabelEquiv_zero (A 1) (isSimplyLaced_A 1),
      Equiv.apply_eq_iff_eq] at happ
    exact absurd (congrArg Fin.val happ) (by decide)
  have hge4 := hK3.four_le_sum_glueMinimum (AddSubgroup.mem_top w) hw_ne
  have hsum : ∑ i : Fin 8, (A 1).glueMinimum (isSimplyLaced_A 1) (w i) = 1 / 2 := by
    rw [Finset.sum_eq_single (0 : Fin 8) (fun j _ hj0 ↦ by simp [w, Pi.single_eq_of_ne hj0])
      (by simp)]
    simp only [w, Pi.single_eq_same]
    rw [glueMinimum_glueLabelEquiv (A 1) (isSimplyLaced_A 1) (1 : Fin ((A 1).glueLabelCount)),
      glueLabelMinimum_A]
    have h1 : ((1 : Fin 2).val : ℚ) = 1 := rfl
    rw [h1]; norm_num
  linarith
end ExplicitPrimeGlueCodes
end DynkinType

namespace NiemeierType
open TauCeti.NiemeierType TauCeti.IntegralLattice
/-- **Niemeier properties and rootless characterization of the Leech lattice**: across all $24$
rows $\gamma$ of `NiemeierType`, $\gamma.\mathrm{lattice}$ is even, unimodular, and positive
definite of rank $24$, with empty norm-$2$ root shell if and only if $\gamma = \mathrm{leech}$. -/
theorem niemeier_classification_and_leech_separation (γ : NiemeierType) :
    γ.lattice.IsEven ∧ γ.lattice.IsUnimodular ∧ γ.lattice.IsPosDef ∧
      Module.finrank ℤ γ.lattice = 24 ∧ (γ.lattice.vectorsOfNorm 2 = ∅ ↔ γ = .leech) :=
  ⟨γ.isEven_lattice, γ.isUnimodular_lattice, γ.isPosDef_lattice,
    γ.finrank_lattice, vectorsOfNorm_two_lattice_eq_empty_iff⟩
end NiemeierType

namespace IntegralLattice
open TauCeti.IntegralLattice
/-- For any positive-semidefinite integral lattice $L$ and any submodule $S \le L$, every nonzero
vector $x$ of `L.restrict S` has integral norm at least `L.minimum`. -/
theorem minimum_le_integralNorm_restrict {V : Type*} [AddCommGroup V] [Module ℚ V]
    {L : IntegralLattice V} (hL : L.IsPosSemidef) (S : Submodule ℤ L)
    {x : L.restrict S} (hx : x ≠ 0) :
    (L.minimum : ℤ) ≤ (L.restrict S).integralNorm x := by
  let s : S := (L.restrictCarrierEquiv S).symm x
  have hsx : L.restrictCarrierEquiv S s = x := (L.restrictCarrierEquiv S).apply_symm_apply x
  have hs0 : (s : L) ≠ 0 := fun h0 ↦ hx <| by
    rw [← hsx, Submodule.coe_eq_zero.mp h0]
    exact (L.restrictCarrierEquiv S).map_zero
  rw [← hsx, L.integralNorm_restrictCarrierEquiv S s]
  exact hL.minimum_le_integralNorm hs0
end IntegralLattice

/-- **Leech sublattice minimum norm bound**: since `leechLattice.minimum = 4`, every nonzero vector
in `leechLattice.restrict S` for any submodule $S \le \Lambda_{24}$ has integral norm $\ge 4$. -/
theorem four_le_integralNorm_restrict_leechLattice (S : Submodule ℤ leechLattice)
    {x : leechLattice.restrict S} (hx : x ≠ 0) :
    4 ≤ (leechLattice.restrict S).integralNorm x := by
  have hle := PaperLib.IntegralLattice.minimum_le_integralNorm_restrict
    isPosDef_leechLattice.isPosSemidef S hx
  rwa [minimum_leechLattice, Nat.cast_ofNat] at hle

end PaperLib
