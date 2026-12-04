module

public import PaperLib.NumberTheory.Iwasawa.DigitMuVanishing.DiamondProjection

/-!
# Regularized and Unregularized Stickelberger Power Series in the Iwasawa Algebra

Building upon `PaperLib.NumberTheory.Iwasawa.DigitMuVanishing.DiamondProjection`, this module
assembles the finite-level regularized Stickelberger elements $\Theta_{n, c}(\chi) \in
\mathcal{O}[\mathbb{Z}/p^n\mathbb{Z}]$ into the Iwasawa $p$-adic $L$-power series
$F_c(\chi, X) \in \mathcal{O}[\![ X ]\!] \simeq
\varprojlim_n \mathcal{O}[\mathbb{Z}/p^n\mathbb{Z}]$. For composite conductors $d p$ with
$\gcd(d, p) = 1$ and nontrivial $d$-component $\chi_d \neq 1$, it constructs the parameter-free
unregularized Stickelberger series $F^{\mathrm{unreg}}(\chi, X)$, proves the exact factorization
$F_c(\chi, X) = R_c(\chi, X) \, F^{\mathrm{unreg}}(\chi, X)$ with $\mu(R_{1 + d p}(\chi, X)) = 0$,
evaluates the $p = 3$ base case, and establishes even-parity sharpness counterexamples.

## Main declarations

* `Iwasawa.DigitMuVanishing.mulUnitModPow`, `Iwasawa.DigitMuVanishing.stickelbergerLevel`,
  `Iwasawa.DigitMuVanishing.stickelbergerSeries`,
  `Iwasawa.DigitMuVanishing.levelCoordinate_stickelbergerSeries`,
  `Iwasawa.DigitMuVanishing.constantCoeff_stickelbergerSeries`:
  regularized Stickelberger group-ring elements, Iwasawa power series, and constant term.
* `Iwasawa.DigitMuVanishing.charModD`, `Iwasawa.DigitMuVanishing.charModP`,
  `Iwasawa.DigitMuVanishing.regularizerLevel`, `Iwasawa.DigitMuVanishing.regularizerSeries`,
  `Iwasawa.DigitMuVanishing.unregFiberWeight`,
  `Iwasawa.DigitMuVanishing.unregStickelbergerLevel`,
  `Iwasawa.DigitMuVanishing.unregStickelbergerSeries`:
  CRT character factors, regularizer series, and unregularized Stickelberger series.
* `Iwasawa.DigitMuVanishing.muInvariant_regularizerSeries_one_add_mul_prime`,
  `Iwasawa.DigitMuVanishing.stickelbergerSeries_eq_regularizerSeries_mul_unreg`,
  `Iwasawa.DigitMuVanishing.muInvariant_stickelbergerSeries_one_add_mul_prime_eq_unreg`:
  exact factorization $F_c = R_c \cdot F^{\mathrm{unreg}}$ and unconditional $\mu$-invariance.
* `Iwasawa.DigitMuVanishing.teichmullerMulChar`,
  `Iwasawa.DigitMuVanishing.constantCoeff_stickelbergerSeries_three`,
  `Iwasawa.DigitMuVanishing.muInvariant_stickelbergerSeries_three`,
  `Iwasawa.DigitMuVanishing.stickelbergerSeries_eq_zero_of_even`,
  `Iwasawa.DigitMuVanishing.unregStickelbergerSeries_eq_zero_of_even`,
  `Iwasawa.DigitMuVanishing.nontrivial_even_conductor_five_sharpness`:
  Teichmüller character, concrete $p = 3$ unit evaluation, and even-parity sharpness theorems.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM 83, Springer, 1997,
  §§7.2 and 7.5.
* B. Ferrero and L. C. Washington, *The Iwasawa invariant $\mu_p$ vanishes for abelian number
  fields*, Ann. of Math. (2) **109** (1979), 377–395.
-/

@[expose] public section

open IsLocalRing PowerSeries

namespace Iwasawa.DigitMuVanishing

private lemma coeff_finset_sum {α O G : Type*} [Semiring O] (s : Finset α)
    (f : α → MonoidAlgebra O G) (g : G) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

private lemma single_finset_sum {α O G : Type*} [Semiring O] (g : G) (s : Finset α)
    (f : α → O) :
    MonoidAlgebra.single g (∑ i ∈ s, f i) = ∑ i ∈ s, MonoidAlgebra.single g (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact MonoidAlgebra.single_zero g
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, MonoidAlgebra.single_add, ih]

private lemma levelTransition_of_succ {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O]
    (f : ∀ n, MonoidAlgebra O (Multiplicative (ZMod (p ^ n))))
    (hf : ∀ n, TauCeti.Iwasawa.levelTransition p O (Nat.le_succ n) (f (n + 1)) = f n)
    {m n : ℕ} (hmn : m ≤ n) :
    TauCeti.Iwasawa.levelTransition p O hmn (f n) = f m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero =>
    have h0 : m ≤ m := le_rfl
    change TauCeti.Iwasawa.levelTransition p O h0 (f m) = f m
    rw [TauCeti.Iwasawa.levelTransition_self]
    rfl
  | succ k ih =>
    have h1 : m ≤ m + k := Nat.le_add_right m k
    have h2 : m + k ≤ (m + k) + 1 := Nat.le_succ (m + k)
    have hcomp := TauCeti.Iwasawa.levelTransition_comp_levelTransition p O h1 h2
    have happ := DFunLike.congr_fun hcomp (f ((m + k) + 1))
    rw [AlgHom.comp_apply, hf (m + k), ih h1] at happ
    exact happ.symm

/-! ### 1. Regularized Stickelberger Elements and the Iwasawa Power Series -/

section RegularizedSeries

private lemma zmod_cast_val_castHom {A B C : ℕ} [NeZero B] [NeZero C]
    (hAB : A ∣ B) (hBC : B ∣ C) (x : ZMod C) :
    ((ZMod.castHom hBC (ZMod B) x).val : ZMod A) = (x.val : ZMod A) := by
  have h1 : ZMod.castHom hAB (ZMod A) (ZMod.castHom hBC (ZMod B) x) =
      ((ZMod.castHom hBC (ZMod B) x).val : ZMod A) := by
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  have h2 : ZMod.castHom hAB (ZMod A) (ZMod.castHom hBC (ZMod B) x) =
      ZMod.castHom (hAB.trans hBC) (ZMod A) x := by
    rw [← RingHom.comp_apply, ZMod.castHom_comp]
  rw [← h1, h2, ZMod.castHom_apply, ZMod.cast_eq_val]

/-- Unit modulo `p ^ (n + 1)` attached to `c * z` when `gcd(c, p) = 1` and `gcd(z.val, p) = 1`. -/
def mulUnitModPow {d p c : ℕ} (hc : Nat.Coprime c p) (n : ℕ)
    (z : ZMod (d * p ^ (n + 1))) (hz : z.val.Coprime p) : (ZMod (p ^ (n + 1)))ˣ :=
  ZMod.unitOfCoprime c (hc.pow_right (n + 1)) * ZMod.unitOfCoprime z.val (hz.pow_right (n + 1))

/-- Coercion of `mulUnitModPow` to `ZMod (p ^ (n + 1))`. -/
@[scoped simp]
theorem coe_mulUnitModPow {d p c : ℕ} (hc : Nat.Coprime c p) (n : ℕ)
    (z : ZMod (d * p ^ (n + 1))) (hz : z.val.Coprime p) :
    ((mulUnitModPow hc n z hz : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) =
      (c : ZMod (p ^ (n + 1))) * (z.val : ZMod (p ^ (n + 1))) := by
  rw [mulUnitModPow, Units.val_mul, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]

/-- Reduction of `mulUnitModPow` from level `n + 1` to level `n`. -/
theorem unitsMap_mulUnitModPow {d p c : ℕ} [Fact p.Prime] [NeZero d] (hc : Nat.Coprime c p)
    (n : ℕ) (z' : ZMod (d * p ^ (n + 2))) (hz' : z'.val.Coprime p)
    (hz : (ZMod.castHom (Nat.mul_dvd_mul_left d (pow_dvd_pow p (Nat.le_succ (n + 1))))
      (ZMod (d * p ^ (n + 1))) z').val.Coprime p) :
    ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ (n + 1))) (mulUnitModPow hc (n + 1) z' hz') =
      mulUnitModPow hc n
        (ZMod.castHom (Nat.mul_dvd_mul_left d (pow_dvd_pow p (Nat.le_succ (n + 1))))
          (ZMod (d * p ^ (n + 1))) z') hz := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero (d * p ^ (n + 1)) :=
    ⟨Nat.mul_ne_zero (NeZero.ne d) (pow_ne_zero (n + 1) hp_prime.ne_zero)⟩
  have : NeZero (d * p ^ (n + 2)) :=
    ⟨Nat.mul_ne_zero (NeZero.ne d) (pow_ne_zero (n + 2) hp_prime.ne_zero)⟩
  ext
  rw [ZMod.unitsMap_val, ← ZMod.castHom_apply
    (h := pow_dvd_pow p (Nat.le_succ (n + 1))) (R := ZMod (p ^ (n + 1))),
    coe_mulUnitModPow, coe_mulUnitModPow, map_mul, map_natCast, map_natCast]
  congr 1
  exact (zmod_cast_val_castHom (dvd_mul_left (p ^ (n + 1)) d)
    (Nat.mul_dvd_mul_left d (pow_dvd_pow p (Nat.le_succ (n + 1)))) z').symm

/-- The level-`n` regularized Stickelberger element in
`MonoidAlgebra O (Multiplicative (ZMod (p ^ n)))`. -/
noncomputable def stickelbergerLevel {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (d * p)) O) {c : ℕ} (hc : Nat.Coprime c p) (n : ℕ) :
    MonoidAlgebra O (Multiplicative (ZMod (p ^ n))) :=
  ∑ z : {z : ZMod (d * p ^ (n + 1)) // z.val.Coprime p},
    MonoidAlgebra.single
      (diamondProj hp2 n (mulUnitModPow hc n z.1 z.2))
      (χ ((c * z.1.val : ℕ) : ZMod (d * p)) *
        regBernoulliWeight O (isUnit_two_of_mem_maximalIdeal hp2 hp) (d * p ^ (n + 1)) c z.1)

/-- Explicit sum expansion of `stickelbergerLevel`. -/
theorem stickelbergerLevel_def {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (d * p)) O) {c : ℕ} (hc : Nat.Coprime c p) (n : ℕ) :
    stickelbergerLevel hp2 hp χ hc n =
      ∑ z : {z : ZMod (d * p ^ (n + 1)) // z.val.Coprime p},
        MonoidAlgebra.single
          (diamondProj hp2 n (mulUnitModPow hc n z.1 z.2))
          (χ ((c * z.1.val : ℕ) : ZMod (d * p)) *
            regBernoulliWeight O (isUnit_two_of_mem_maximalIdeal hp2 hp)
              (d * p ^ (n + 1)) c z.1) := rfl

/-- One-step transition compatibility of `stickelbergerLevel` from level `n + 1` to level `n`. -/
theorem levelTransition_succ_stickelbergerLevel {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (d * p)) O) {c : ℕ} (hc : Nat.Coprime c p) (n : ℕ) :
    TauCeti.Iwasawa.levelTransition p O (Nat.le_succ n)
        (stickelbergerLevel hp2 hp χ hc (n + 1)) =
      stickelbergerLevel hp2 hp χ hc n := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  set M := d * p ^ (n + 1)
  have : NeZero M := ⟨Nat.mul_ne_zero (NeZero.ne d) (pow_ne_zero _ hp_prime.ne_zero)⟩
  have : NeZero (d * p ^ (n + 2)) :=
    ⟨Nat.mul_ne_zero (NeZero.ne d) (pow_ne_zero _ hp_prime.ne_zero)⟩
  have hM_succ : d * p ^ (n + 2) = p * M := by
    change d * (p ^ (n + 1) * p) = p * (d * p ^ (n + 1))
    ring
  have hdvd_step : M ∣ d * p ^ (n + 2) :=
    Nat.mul_dvd_mul_left d (pow_dvd_pow p (Nat.le_succ (n + 1)))
  set π : ZMod (d * p ^ (n + 2)) →+* ZMod M := ZMod.castHom hdvd_step (ZMod M)
  have hcop_iff (z' : ZMod (d * p ^ (n + 2))) : z'.val.Coprime p ↔ (π z').val.Coprime p := by
    have hcast_p :=
      zmod_cast_val_castHom (dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero n)) d)
        hdvd_step z'
    rw [← ZMod.isUnit_iff_coprime z'.val p, ← ZMod.isUnit_iff_coprime (π z').val p, hcast_p]
  have hchar_eq (z' : ZMod (d * p ^ (n + 2))) :
      ((c * z'.val : ℕ) : ZMod (d * p)) = ((c * (π z').val : ℕ) : ZMod (d * p)) := by
    have hz_dp :=
      zmod_cast_val_castHom (Nat.mul_dvd_mul_left d (dvd_pow_self p (Nat.succ_ne_zero n)))
        hdvd_step z'
    rw [Nat.cast_mul, Nat.cast_mul, hz_dp]
  rw [stickelbergerLevel, map_sum]
  set h2 := isUnit_two_of_mem_maximalIdeal hp2 hp
  have hterm (z' : {z' : ZMod (d * p ^ (n + 2)) // z'.val.Coprime p}) :
      TauCeti.Iwasawa.levelTransition p O (Nat.le_succ n)
        (MonoidAlgebra.single (diamondProj hp2 (n + 1) (mulUnitModPow hc (n + 1) z'.1 z'.2))
          (χ ((c * z'.1.val : ℕ) : ZMod (d * p)) *
            regBernoulliWeight O h2 (d * p ^ (n + 2)) c z'.1)) =
      MonoidAlgebra.single
        (diamondProj hp2 n (mulUnitModPow hc n (π z'.1) ((hcop_iff z'.1).mp z'.2)))
        (χ ((c * (π z'.1).val : ℕ) : ZMod (d * p)) *
          regBernoulliWeight O h2 (d * p ^ (n + 2)) c z'.1) := by
    rw [TauCeti.Iwasawa.levelTransition_single, padicTower_t_diamondProj_succ,
      unitsMap_mulUnitModPow hc n z'.1 z'.2 ((hcop_iff z'.1).mp z'.2), hchar_eq]
  simp only [hterm]
  rw [stickelbergerLevel]
  have hsum_subtype :
      ∑ z' : {z' : ZMod (d * p ^ (n + 2)) // z'.val.Coprime p},
        MonoidAlgebra.single
          (diamondProj hp2 n (mulUnitModPow hc n (π z'.1) ((hcop_iff z'.1).mp z'.2)))
          (χ ((c * (π z'.1).val : ℕ) : ZMod (d * p)) *
            regBernoulliWeight O h2 (d * p ^ (n + 2)) c z'.1) =
      ∑ z : {z : ZMod M // z.val.Coprime p},
        ∑ z' ∈ Finset.univ.filter (fun z' : ZMod (d * p ^ (n + 2)) ↦ π z' = z.1),
          MonoidAlgebra.single
            (diamondProj hp2 n (mulUnitModPow hc n z.1 z.2))
            (χ ((c * z.1.val : ℕ) : ZMod (d * p)) *
              regBernoulliWeight O h2 (d * p ^ (n + 2)) c z') := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun z' : {z' : ZMod (d * p ^ (n + 2)) // z'.val.Coprime p} ↦
        (⟨π z'.1, (hcop_iff z'.1).mp z'.2⟩ : {z : ZMod M // z.val.Coprime p}))
      (fun _ _ ↦ Finset.mem_univ _)]
    have h1_lt : 1 < d * p ^ (n + 2) :=
      lt_of_lt_of_le hp_prime.one_lt
        (le_trans (Nat.le_self_pow (Nat.succ_ne_zero (n + 1)) p)
          (Nat.le_mul_of_pos_left _ (NeZero.pos d)))
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    refine Finset.sum_nbij'
      (fun z' ↦ z'.1)
      (fun z' ↦ if hz' : z'.val.Coprime p then ⟨z', hz'⟩
        else ⟨(1 : ℕ), (ZMod.val_natCast_of_lt h1_lt).symm ▸ Nat.coprime_one_left p⟩)
      (fun z' hz' ↦ ?_)
      (fun z' hz' ↦ ?_)
      (fun z' _ ↦
        (dite_eq_left_iff.mpr fun hnot ↦ absurd z'.2 hnot).trans (Subtype.eta z' z'.2))
      (fun z' hz' ↦ ?_)
      (fun z' hz' ↦ ?_)
    · rw [Finset.mem_filter] at hz' ⊢
      exact ⟨Finset.mem_univ _, congrArg Subtype.val hz'.2⟩
    · rw [Finset.mem_filter] at hz' ⊢
      have hcop_z' : z'.val.Coprime p := (hcop_iff z').mpr (hz'.2 ▸ z.2)
      split_ifs
      exact ⟨Finset.mem_univ _, Subtype.ext hz'.2⟩
    · rw [Finset.mem_filter] at hz'
      have hcop_z' : z'.val.Coprime p := (hcop_iff z').mpr (hz'.2 ▸ z.2)
      split_ifs
      rfl
    · rw [Finset.mem_filter] at hz'
      have heq : π z'.1 = z.1 := congrArg Subtype.val hz'.2
      congr 1
      · congr 1
        ext
        rw [coe_mulUnitModPow, coe_mulUnitModPow, heq]
      · rw [heq]
  rw [hsum_subtype]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [← single_finset_sum, ← Finset.mul_sum]
  congr 2
  set instPM : NeZero (p * M) := ⟨Nat.mul_ne_zero hp_prime.ne_zero (NeZero.ne M)⟩
  have hcongr (A : ℕ) (hA : A = p * M) (hdvd : M ∣ A) (instA : NeZero A) :
      ∑ z' ∈ (@Finset.univ (ZMod A) (@ZMod.fintype A instA)).filter
          (fun z' : ZMod A ↦ ZMod.castHom hdvd (ZMod M) z' = z.1),
        regBernoulliWeight O h2 A c z' = regBernoulliWeight O h2 M c z.1 := by
    subst hA
    obtain rfl : instA = instPM := Subsingleton.elim _ _
    exact sum_regBernoulliWeight_lifts h2 hc z.1
  exact hcongr (d * p ^ (n + 2)) hM_succ hdvd_step inferInstance

/-- Transition compatibility of `stickelbergerLevel` across all levels `m ≤ n`. -/
theorem levelTransition_stickelbergerLevel {p d m n : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (d * p)) O) {c : ℕ} (hc : Nat.Coprime c p) (hmn : m ≤ n) :
    TauCeti.Iwasawa.levelTransition p O hmn (stickelbergerLevel hp2 hp χ hc n) =
      stickelbergerLevel hp2 hp χ hc m :=
  levelTransition_of_succ _ (levelTransition_succ_stickelbergerLevel hp2 hp χ hc) hmn

/-- The family `stickelbergerLevel` belongs to `TauCeti.Iwasawa.levelLimit p O`. -/
theorem stickelbergerLevel_mem_levelLimit {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (d * p)) O) {c : ℕ} (hc : Nat.Coprime c p) :
    (fun n ↦ stickelbergerLevel hp2 hp χ hc n) ∈ TauCeti.Iwasawa.levelLimit p O := by
  rw [TauCeti.Iwasawa.mem_levelLimit]
  intro m n hmn
  exact levelTransition_stickelbergerLevel hp2 hp χ hc hmn

/-- The regularized Iwasawa Stickelberger `p`-adic `L`-power series `F_c(χ, X) ∈ O⟦X⟧`. -/
noncomputable def stickelbergerSeries {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (d * p)) O) {c : ℕ} (hc : Nat.Coprime c p) : O⟦X⟧ :=
  (TauCeti.Iwasawa.iwasawaCoordinateEquiv hp).symm
    ⟨fun n ↦ stickelbergerLevel hp2 hp χ hc n, stickelbergerLevel_mem_levelLimit hp2 hp χ hc⟩

/-- The level-`n` Iwasawa coordinate of `stickelbergerSeries` recovers `stickelbergerLevel`. -/
@[scoped simp]
theorem levelCoordinate_stickelbergerSeries {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (d * p)) O) {c : ℕ} (hc : Nat.Coprime c p) (n : ℕ) :
    TauCeti.Iwasawa.levelCoordinate hp n (stickelbergerSeries hp2 hp χ hc) =
      stickelbergerLevel hp2 hp χ hc n :=
  TauCeti.Iwasawa.levelCoordinate_iwasawaCoordinateEquiv_symm hp _ n

/-- Explicit formula for the constant coefficient `F_c(χ, 0)` of `stickelbergerSeries`. -/
theorem constantCoeff_stickelbergerSeries {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (d * p)) O) {c : ℕ} (hc : Nat.Coprime c p) :
    constantCoeff (stickelbergerSeries hp2 hp χ hc) =
      ∑ z ∈ Finset.univ.filter (fun z : ZMod (d * p) ↦ z.val.Coprime p),
        χ ((c * z.val : ℕ) : ZMod (d * p)) *
          regBernoulliWeight O (isUnit_two_of_mem_maximalIdeal hp2 hp) (d * p) c z := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero (d * p) := ⟨Nat.mul_ne_zero (NeZero.ne d) hp_prime.ne_zero⟩
  have : NeZero (d * p ^ 1) := ⟨Nat.mul_ne_zero (NeZero.ne d) (pow_ne_zero 1 hp_prime.ne_zero)⟩
  have h0 :=
    TauCeti.Iwasawa.levelCoordinate_zero_eq_single_constantCoeff hp
      (stickelbergerSeries hp2 hp χ hc)
  rw [levelCoordinate_stickelbergerSeries] at h0
  have hcoeff := congrArg (fun x ↦ x.coeff 1) h0.symm
  rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hcoeff
  rw [hcoeff, stickelbergerLevel, coeff_finset_sum]
  have hsub : Subsingleton (Multiplicative (ZMod (p ^ 0))) := by
    rw [pow_zero]
    exact Multiplicative.toAdd.subsingleton
  have h1 (z : {z : ZMod (d * p ^ 1) // z.val.Coprime p}) :
      (MonoidAlgebra.single (diamondProj hp2 0 (mulUnitModPow hc 0 z.1 z.2))
        (χ ((c * z.1.val : ℕ) : ZMod (d * p)) *
          regBernoulliWeight O (isUnit_two_of_mem_maximalIdeal hp2 hp) (d * p ^ 1) c z.1)).coeff 1 =
      χ ((c * z.1.val : ℕ) : ZMod (d * p)) *
        regBernoulliWeight O (isUnit_two_of_mem_maximalIdeal hp2 hp) (d * p ^ 1) c z.1 := by
    rw [Subsingleton.elim (diamondProj hp2 0 (mulUnitModPow hc 0 z.1 z.2)) 1,
      MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  simp only [h1]
  set instDP : NeZero (d * p) := inferInstance
  have hcongr (A : ℕ) (hA : A = d * p) (instA : NeZero A) :
      (@Finset.univ {z : ZMod A // z.val.Coprime p}
        (@Subtype.fintype (ZMod A) (fun z ↦ z.val.Coprime p) _ (@ZMod.fintype A instA))).sum
        (fun z ↦ χ ((c * z.1.val : ℕ) : ZMod (d * p)) *
          regBernoulliWeight O (isUnit_two_of_mem_maximalIdeal hp2 hp) A c z.1) =
      ∑ z ∈ Finset.univ.filter (fun z : ZMod (d * p) ↦ z.val.Coprime p),
        χ ((c * z.val : ℕ) : ZMod (d * p)) *
          regBernoulliWeight O (isUnit_two_of_mem_maximalIdeal hp2 hp) (d * p) c z := by
    subst hA
    obtain rfl : instA = instDP := Subsingleton.elim _ _
    exact (Finset.sum_subtype (Finset.univ.filter (fun z : ZMod (d * p) ↦ z.val.Coprime p))
      (fun _ ↦ Finset.mem_filter.trans
        ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩)
      (fun z : ZMod (d * p) ↦ χ ((c * z.val : ℕ) : ZMod (d * p)) *
        regBernoulliWeight O (isUnit_two_of_mem_maximalIdeal hp2 hp) (d * p) c z)).symm
  exact hcongr (d * p ^ 1) (by rw [pow_one]) inferInstance

end RegularizedSeries

/-! ### 2. Composite Conductor `d * p`, Unregularized Series, and Regularizer Factorization -/

section CompositeUnregularized

/-- The `ZMod d`-component `χ_d` of `χ : MulChar (ZMod (d * p)) O` for `gcd(d, p) = 1`. -/
noncomputable def charModD {d p : ℕ} (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] (χ : MulChar (ZMod (d * p)) O) : MulChar (ZMod d) O :=
  MulChar.ofUnitHom <|
    (χ.toUnitHom.comp (Units.map (ZMod.chineseRemainder hd_cop).symm.toMonoidHom)).comp
      (MulEquiv.prodUnits.symm.toMonoidHom.comp (MonoidHom.inl (ZMod d)ˣ (ZMod p)ˣ))

/-- The `ZMod p`-component `χ_p` of `χ : MulChar (ZMod (d * p)) O` for `gcd(d, p) = 1`. -/
noncomputable def charModP {d p : ℕ} (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] (χ : MulChar (ZMod (d * p)) O) : MulChar (ZMod p) O :=
  MulChar.ofUnitHom <|
    (χ.toUnitHom.comp (Units.map (ZMod.chineseRemainder hd_cop).symm.toMonoidHom)).comp
      (MulEquiv.prodUnits.symm.toMonoidHom.comp (MonoidHom.inr (ZMod d)ˣ (ZMod p)ˣ))

/-- Evaluation of `charModD` on a unit `u : (ZMod d)ˣ`. -/
theorem charModD_unit_apply {d p : ℕ} (hd_cop : Nat.Coprime d p) {O : Type*} [CommRing O]
    (χ : MulChar (ZMod (d * p)) O) (u : (ZMod d)ˣ) :
    charModD hd_cop χ (u : ZMod d) = χ ((ZMod.chineseRemainder hd_cop).symm (u, 1)) := by
  rw [charModD, MulChar.ofUnitHom_coe]
  rfl

/-- Evaluation of `charModP` on a unit `v : (ZMod p)ˣ`. -/
theorem charModP_unit_apply {d p : ℕ} (hd_cop : Nat.Coprime d p) {O : Type*} [CommRing O]
    (χ : MulChar (ZMod (d * p)) O) (v : (ZMod p)ˣ) :
    charModP hd_cop χ (v : ZMod p) = χ ((ZMod.chineseRemainder hd_cop).symm (1, v)) := by
  rw [charModP, MulChar.ofUnitHom_coe]
  rfl

/-- Exact Chinese remainder factorization `χ x = χ_d (x mod d) * χ_p (x mod p)`. -/
theorem mulChar_eq_charModD_mul_charModP {d p : ℕ} (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] (χ : MulChar (ZMod (d * p)) O) (x : ZMod (d * p)) :
    χ x =
      charModD hd_cop χ (ZMod.castHom (dvd_mul_right d p) (ZMod d) x) *
        charModP hd_cop χ (ZMod.castHom (dvd_mul_left p d) (ZMod p) x) := by
  set e := ZMod.chineseRemainder hd_cop
  have hfst : (e x).1 = ZMod.castHom (dvd_mul_right d p) (ZMod d) x := by
    change (ZMod.cast x : ZMod d × ZMod p).1 = _
    rw [Prod.fst_zmod_cast, ZMod.castHom_apply]
  have hsnd : (e x).2 = ZMod.castHom (dvd_mul_left p d) (ZMod p) x := by
    change (ZMod.cast x : ZMod d × ZMod p).2 = _
    rw [Prod.snd_zmod_cast, ZMod.castHom_apply]
  rw [← hfst, ← hsnd]
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    set uv := MulEquiv.prodUnits (Units.map e.toMonoidHom u)
    have huv1 : (uv.1 : ZMod d) = (e u).1 := rfl
    have huv2 : (uv.2 : ZMod p) = (e u).2 := rfl
    rw [← huv1, ← huv2, charModD_unit_apply, charModP_unit_apply, ← map_mul, ← map_mul]
    congr 1
    have hprod : ((uv.1 : ZMod d), (1 : ZMod p)) * (1, (uv.2 : ZMod p)) = e u := by
      rw [Prod.mk_mul_mk, mul_one, one_mul, huv1, huv2]
    rw [hprod, e.symm_apply_apply]
  · have hnot : ¬ IsUnit (e x) := fun h ↦ hx (by
      have hs := h.map e.symm
      rwa [e.symm_apply_apply] at hs)
    rw [Prod.isUnit_iff, not_and_or] at hnot
    rw [MulChar.map_nonunit χ hx]
    rcases hnot with h1 | h2
    · rw [MulChar.map_nonunit _ h1, zero_mul]
    · rw [MulChar.map_nonunit _ h2, mul_zero]

/-- On natural-number casts, `χ m = χ_d m * χ_p m`. -/
theorem mulChar_natCast_eq_charModD_mul_charModP {d p : ℕ} (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] (χ : MulChar (ZMod (d * p)) O) (m : ℕ) :
    χ (m : ZMod (d * p)) = charModD hd_cop χ (m : ZMod d) * charModP hd_cop χ (m : ZMod p) := by
  rw [mulChar_eq_charModD_mul_charModP hd_cop χ (m : ZMod (d * p)),
    map_natCast (ZMod.castHom (dvd_mul_right d p) (ZMod d)),
    map_natCast (ZMod.castHom (dvd_mul_left p d) (ZMod p))]

/-- When `χ_d ≠ 1` over an integral domain `O`, summing `χ_d (s + j * p ^ (n + 1))` over
`j : Fin d` vanishes identically. -/
theorem sum_charModD_lifts_eq_zero {d p : ℕ} [NeZero d] (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] [IsDomain O] {χ_d : MulChar (ZMod d) O} (hχd : χ_d ≠ 1)
    (s n : ℕ) :
    ∑ j : Fin d, χ_d ((s + j.val * p ^ (n + 1) : ℕ) : ZMod d) = 0 := by
  set up : (ZMod d)ˣ := ZMod.unitOfCoprime p hd_cop.symm ^ (n + 1)
  have hp_unit : (up : ZMod d) = (p : ZMod d) ^ (n + 1) := by
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime]
  have hbij :
      ∑ j : Fin d, χ_d ((s + j.val * p ^ (n + 1) : ℕ) : ZMod d) =
        ∑ m : ZMod d, χ_d m := by
    refine Finset.sum_nbij'
      (fun j ↦ ((s + j.val * p ^ (n + 1) : ℕ) : ZMod d))
      (fun m ↦ ⟨((m - (s : ZMod d)) * (↑up⁻¹ : ZMod d)).val, ZMod.val_lt _⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun j _ ↦ ?_)
      (fun m _ ↦ ?_)
      (fun _ _ ↦ rfl)
    · ext
      have h1 :
          ((((s + j.val * p ^ (n + 1) : ℕ) : ZMod d) - (s : ZMod d)) * (↑up⁻¹ : ZMod d)) =
            (j.val : ZMod d) := by
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, add_sub_cancel_left, ← hp_unit,
          mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      change (((((s + j.val * p ^ (n + 1) : ℕ) : ZMod d) - (s : ZMod d)) * (↑up⁻¹ : ZMod d)).val) =
        j.val
      rw [h1, ZMod.val_natCast_of_lt j.isLt]
    · rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_zmod_val, ← hp_unit,
        mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one, add_sub_cancel]
  rw [hbij]
  exact χ_d.sum_eq_zero_of_ne_one hχd

/-- The level-`n` regularizer element `1 - c χ(c) [⟨c⟩_{p, n}] ∈ O[ℤ/p^nℤ]`. -/
noncomputable def regularizerLevel {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] (χ : MulChar (ZMod (d * p)) O) {c : ℕ} (hc : Nat.Coprime c p)
    (n : ℕ) : MonoidAlgebra O (Multiplicative (ZMod (p ^ n))) :=
  1 - MonoidAlgebra.single
    (diamondProj hp2 n (ZMod.unitOfCoprime c (hc.pow_right (n + 1))))
    ((c : O) * χ (c : ZMod (d * p)))

/-- The family `regularizerLevel` belongs to `TauCeti.Iwasawa.levelLimit p O`. -/
theorem regularizerLevel_mem_levelLimit {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] (χ : MulChar (ZMod (d * p)) O) {c : ℕ} (hc : Nat.Coprime c p) :
    (fun n ↦ regularizerLevel hp2 χ hc n) ∈ TauCeti.Iwasawa.levelLimit p O := by
  rw [TauCeti.Iwasawa.mem_levelLimit]
  intro m n hmn
  rw [regularizerLevel, regularizerLevel, map_sub, map_one, TauCeti.Iwasawa.levelTransition_single,
    padicTower_t_diamondProj hp2 hmn]
  refine congrArg (fun u ↦ 1 - MonoidAlgebra.single (diamondProj hp2 m u) _) ?_
  ext
  rw [ZMod.unitsMap_val, ← ZMod.castHom_apply
    (h := pow_dvd_pow p (Nat.add_le_add_right hmn 1)) (R := ZMod (p ^ (m + 1))),
    ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, map_natCast]

/-- The regularizer power series `R_c(χ, X) ∈ O⟦X⟧` corresponding to `regularizerLevel`. -/
noncomputable def regularizerSeries {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (d * p)) O) {c : ℕ} (hc : Nat.Coprime c p) : O⟦X⟧ :=
  (TauCeti.Iwasawa.iwasawaCoordinateEquiv hp).symm
    ⟨fun n ↦ regularizerLevel hp2 χ hc n, regularizerLevel_mem_levelLimit hp2 χ hc⟩

@[scoped simp]
theorem levelCoordinate_regularizerSeries {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (d * p)) O) {c : ℕ} (hc : Nat.Coprime c p) (n : ℕ) :
    TauCeti.Iwasawa.levelCoordinate hp n (regularizerSeries hp2 hp χ hc) =
      regularizerLevel hp2 χ hc n :=
  TauCeti.Iwasawa.levelCoordinate_iwasawaCoordinateEquiv_symm hp _ n

/-- Constant coefficient of `regularizerSeries` is `1 - (c : O) * χ c`. -/
theorem constantCoeff_regularizerSeries {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (d * p)) O) {c : ℕ} (hc : Nat.Coprime c p) :
    constantCoeff (regularizerSeries hp2 hp χ hc) = 1 - (c : O) * χ (c : ZMod (d * p)) := by
  have h0 :=
    TauCeti.Iwasawa.levelCoordinate_zero_eq_single_constantCoeff hp
      (regularizerSeries hp2 hp χ hc)
  rw [levelCoordinate_regularizerSeries, regularizerLevel] at h0
  have hsub : Subsingleton (Multiplicative (ZMod (p ^ 0))) := by
    rw [pow_zero]
    exact Multiplicative.toAdd.subsingleton
  rw [Subsingleton.elim (diamondProj hp2 0 (ZMod.unitOfCoprime c (hc.pow_right 1))) 1,
    MonoidAlgebra.one_def, ← MonoidAlgebra.single_sub] at h0
  have hcoeff := congrArg (fun x ↦ x.coeff 1) h0.symm
  rwa [MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
    Finsupp.single_eq_same] at hcoeff

/-- Whenever `1 - (c : O) * χ c ∉ maximalIdeal O`, `regularizerSeries` is a unit in `O⟦X⟧`. -/
theorem isUnit_regularizerSeries_of_notMem_maximalIdeal {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (d * p)) O) {c : ℕ} (hc : Nat.Coprime c p)
    (hunit : 1 - (c : O) * χ (c : ZMod (d * p)) ∉ maximalIdeal O) :
    IsUnit (regularizerSeries hp2 hp χ hc) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_regularizerSeries, ← notMem_maximalIdeal]
  exact hunit

/-- For every `d` and `p`, `1 + d * p` is coprime to `p`. -/
theorem coprime_one_add_mul_prime (d p : ℕ) : Nat.Coprime (1 + d * p) p := by
  rw [Nat.coprime_comm, Nat.coprime_add_mul_right_right]
  exact Nat.coprime_one_right p

/-- Over a complete DVR `O`, for the universal regularizing parameter `c = 1 + d * p` (with
`gcd(d, p) = 1`), `regularizerSeries` has `μ`-invariant `0`. -/
theorem muInvariant_regularizerSeries_one_add_mul_prime
    {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (d * p)) O) :
    (regularizerSeries hp2 hp χ (coprime_one_add_mul_prime d p)).muInvariant = 0 := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have hpow_zmod (m : ℕ) :
      (1 + (p : ZMod (p ^ 2))) ^ m =
        1 + (m : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [pow_succ (1 + (p : ZMod (p ^ 2))) k, ih, Nat.cast_succ]
      have hp2_zero : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
        rw [← Nat.cast_mul, ← sq, ZMod.natCast_self]
      calc
        (1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (1 + (p : ZMod (p ^ 2))) =
            1 + ((k : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)) +
              (k : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by ring
        _ = 1 + ((k : ZMod (p ^ 2)) + 1) * (p : ZMod (p ^ 2)) := by
          rw [hp2_zero, mul_zero, add_zero]
  have hpow :
      unitModPow p 2 (oneAddPUnit p) ^ d =
        ZMod.unitOfCoprime (1 + d * p) ((coprime_one_add_mul_prime d p).pow_right 2) := by
    ext
    rw [Units.val_pow_eq_pow_val, coe_unitModPow_apply, val_oneAddPUnit, map_add, map_one,
      map_natCast, ZMod.coe_unitOfCoprime, Nat.cast_add, Nat.cast_one, Nat.cast_mul]
    exact hpow_zmod d
  have hproj :
      diamondProj hp2 1
        (ZMod.unitOfCoprime (1 + d * p) ((coprime_one_add_mul_prime d p).pow_right 2)) =
      Multiplicative.ofAdd (d : ZMod (p ^ 1)) := by
    rw [← hpow, map_pow, diamondProj_oneAddPUnit, ← ofAdd_nsmul, nsmul_one]
  have hd_ne : Multiplicative.ofAdd (d : ZMod (p ^ 1)) ≠ (1 : Multiplicative (ZMod (p ^ 1))) := by
    intro h1
    have hd0 : (d : ZMod p) = 0 := by
      have h2 := congrArg Multiplicative.toAdd h1
      rw [toAdd_ofAdd, toAdd_one] at h2
      have h3 := congrArg (ZMod.ringEquivCongr (pow_one p)) h2
      simpa using h3
    exact ((ZMod.isUnit_iff_coprime d p).mpr hd_cop).ne_zero hd0
  refine muInvariant_eq_zero_of_coeff_levelCoordinate_notMem_maximalIdeal hp (n := 1) (g := 1) ?_
  rw [levelCoordinate_regularizerSeries, regularizerLevel, hproj, MonoidAlgebra.one_def,
    MonoidAlgebra.coeff_sub, Finsupp.sub_apply, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hd_ne.symm,
    sub_zero]
  exact fun h1 ↦ (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- The `O`-valued `d`-fiber weight `(d : O)⁻¹ * ∑ j : Fin d, j * χ (s + j * p ^ (n + 1))` for the
unregularized Stickelberger element when `gcd(d, p) = 1`. -/
noncomputable def unregFiberWeight {p d : ℕ} (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (d * p)) O) (n s : ℕ) : O :=
  (↑(isUnit_natCast_of_coprime_of_mem_maximalIdeal hd_cop hp).unit⁻¹ : O) *
    ∑ j : Fin d, (j.val : O) * χ ((s + j.val * p ^ (n + 1) : ℕ) : ZMod (d * p))

/-- Explicit formula for `unregFiberWeight`. -/
theorem unregFiberWeight_def {p d : ℕ} (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (d * p)) O) (n s : ℕ) :
    unregFiberWeight hd_cop hp χ n s =
      (↑(isUnit_natCast_of_coprime_of_mem_maximalIdeal hd_cop hp).unit⁻¹ : O) *
        ∑ j : Fin d, (j.val : O) * χ ((s + j.val * p ^ (n + 1) : ℕ) : ZMod (d * p)) := rfl

/-- The level-`n` unregularized Stickelberger element in `O[ℤ/p^nℤ]`. -/
noncomputable def unregStickelbergerLevel {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hd_cop : Nat.Coprime d p) {O : Type*} [CommRing O] [IsLocalRing O]
    (hp : (p : O) ∈ maximalIdeal O) (χ : MulChar (ZMod (d * p)) O) (n : ℕ) :
    MonoidAlgebra O (Multiplicative (ZMod (p ^ n))) :=
  ∑ u : (ZMod (p ^ (n + 1)))ˣ,
    MonoidAlgebra.single (diamondProj hp2 n u)
      (unregFiberWeight hd_cop hp χ n (u : ZMod (p ^ (n + 1))).val)

/-- Explicit sum expansion of `unregStickelbergerLevel`. -/
theorem unregStickelbergerLevel_def {p d : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hd_cop : Nat.Coprime d p) {O : Type*} [CommRing O] [IsLocalRing O]
    (hp : (p : O) ∈ maximalIdeal O) (χ : MulChar (ZMod (d * p)) O) (n : ℕ) :
    unregStickelbergerLevel hp2 hd_cop hp χ n =
      ∑ u : (ZMod (p ^ (n + 1)))ˣ,
        MonoidAlgebra.single (diamondProj hp2 n u)
          (unregFiberWeight hd_cop hp χ n (u : ZMod (p ^ (n + 1))).val) := rfl

/-- Clearing the `(d : O)⁻¹` factor in `unregFiberWeight`. -/
theorem mul_d_unregFiberWeight {p d : ℕ} (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O)
    (χ : MulChar (ZMod (d * p)) O) (n s : ℕ) :
    (d : O) * unregFiberWeight hd_cop hp χ n s =
      ∑ j : Fin d, (j.val : O) * χ ((s + j.val * p ^ (n + 1) : ℕ) : ZMod (d * p)) := by
  rw [unregFiberWeight, ← mul_assoc,
    IsUnit.mul_val_inv (isUnit_natCast_of_coprime_of_mem_maximalIdeal hd_cop hp), one_mul]

private lemma sum_chi_lifts_eq_zero {p d : ℕ} [NeZero d] (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] [IsDomain O] {χ : MulChar (ZMod (d * p)) O}
    (hχd : charModD hd_cop χ ≠ 1) (s n : ℕ) :
    ∑ j : Fin d, χ ((s + j.val * p ^ (n + 1) : ℕ) : ZMod (d * p)) = 0 := by
  have h1 (j : Fin d) :
      χ ((s + j.val * p ^ (n + 1) : ℕ) : ZMod (d * p)) =
        charModP hd_cop χ (s : ZMod p) *
          charModD hd_cop χ ((s + j.val * p ^ (n + 1) : ℕ) : ZMod d) := by
    rw [mulChar_natCast_eq_charModD_mul_charModP hd_cop χ, mul_comm]
    congr 1
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, ZMod.natCast_self,
      zero_pow (Nat.succ_ne_zero n), mul_zero, add_zero]
  simp only [h1, ← Finset.mul_sum, sum_charModD_lifts_eq_zero hd_cop hχd, mul_zero]

/-- One-step tower compatibility of `unregStickelbergerLevel` when `χ_d ≠ 1`. -/
theorem levelTransition_succ_unregStickelbergerLevel
    {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχd : charModD hd_cop χ ≠ 1) (n : ℕ) :
    TauCeti.Iwasawa.levelTransition p O (Nat.le_succ n)
        (unregStickelbergerLevel hp2 hd_cop hp χ (n + 1)) =
      unregStickelbergerLevel hp2 hd_cop hp χ n := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have hd_pos : 0 < d := NeZero.pos d
  have hp_pos : 0 < p := hp_prime.pos
  set hd_unit := isUnit_natCast_of_coprime_of_mem_maximalIdeal hd_cop hp
  set h2_unit := isUnit_two_of_mem_maximalIdeal hp2 hp
  rw [unregStickelbergerLevel, map_sum]
  simp only [TauCeti.Iwasawa.levelTransition_single, padicTower_t_diamondProj_succ]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ (n + 1))))
    (fun _ _ ↦ Finset.mem_univ _)]
  rw [unregStickelbergerLevel]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hcongr :
      ∑ u' ∈ Finset.univ.filter
          (fun u' : (ZMod (p ^ (n + 2)))ˣ ↦
            ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ (n + 1))) u' = u),
        MonoidAlgebra.single
          (diamondProj hp2 n (ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ (n + 1))) u'))
          (unregFiberWeight hd_cop hp χ (n + 1) (u' : ZMod (p ^ (n + 2))).val) =
      ∑ u' ∈ Finset.univ.filter
          (fun u' : (ZMod (p ^ (n + 2)))ˣ ↦
            ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ (n + 1))) u' = u),
        MonoidAlgebra.single (diamondProj hp2 n u)
          (unregFiberWeight hd_cop hp χ (n + 1) (u' : ZMod (p ^ (n + 2))).val) :=
    Finset.sum_congr rfl fun _ hu' ↦ by rw [(Finset.mem_filter.mp hu').2]
  rw [hcongr, ← single_finset_sum]
  congr 1
  set s := (u : ZMod (p ^ (n + 1))).val
  have hs_lt : s < p ^ (n + 1) := (u : ZMod (p ^ (n + 1))).val_lt
  have hs_cop : s.Coprime p :=
    (Nat.coprime_pow_right_iff (Nat.succ_pos n) s p).mp
      ((ZMod.isUnit_iff_coprime s (p ^ (n + 1))).mp
        ((ZMod.natCast_zmod_val (u : ZMod (p ^ (n + 1)))).symm ▸ u.isUnit))
  have hlt_lift (i : ℕ) (hi : i < p) : s + i * p ^ (n + 1) < p ^ (n + 2) := by
    calc
      s + i * p ^ (n + 1) < (i + 1) * p ^ (n + 1) := by linarith
      _ ≤ p * p ^ (n + 1) := Nat.mul_le_mul_right _ hi
      _ = p ^ (n + 2) := (pow_succ' p (n + 1)).symm
  have hcop_lift (i : ℕ) : (s + i * p ^ (n + 1)).Coprime (p ^ (n + 2)) := by
    refine (Nat.Coprime.pow_right (n + 2)) ?_
    have heq : s + i * p ^ (n + 1) = s + (i * p ^ n) * p := by
      rw [pow_succ']
      ring
    rw [heq, Nat.coprime_comm, Nat.coprime_add_mul_right_right]
    exact hs_cop.symm
  have hlifts :
      ∑ u' ∈ Finset.univ.filter
          (fun u' : (ZMod (p ^ (n + 2)))ˣ ↦
            ZMod.unitsMap (pow_dvd_pow p (Nat.le_succ (n + 1))) u' = u),
        unregFiberWeight hd_cop hp χ (n + 1) (u' : ZMod (p ^ (n + 2))).val =
      ∑ i ∈ Finset.range p, unregFiberWeight hd_cop hp χ (n + 1) (s + i * p ^ (n + 1)) := by
    symm
    refine Finset.sum_nbij' (fun i ↦ ZMod.unitOfCoprime (s + i * p ^ (n + 1)) (hcop_lift i))
      (fun u' ↦ (u' : ZMod (p ^ (n + 2))).val / p ^ (n + 1))
      (fun _ _ ↦ ?_) (fun u' _ ↦ Finset.mem_range.mpr ?_)
      (fun i hi ↦ ?_) (fun u' hu' ↦ ?_) (fun i hi ↦ ?_)
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      ext
      rw [ZMod.unitsMap_val, ← ZMod.castHom_apply
        (h := pow_dvd_pow p (Nat.le_succ (n + 1))) (R := ZMod (p ^ (n + 1))),
        ZMod.coe_unitOfCoprime, map_natCast, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_self, mul_zero, add_zero]
      exact ZMod.natCast_zmod_val (u : ZMod (p ^ (n + 1)))
    · exact Nat.div_lt_of_lt_mul ((u' : ZMod (p ^ (n + 2))).val_lt.trans_eq (pow_succ p (n + 1)))
    · rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (hlt_lift i (Finset.mem_range.mp hi)),
        Nat.add_mul_div_right _ _ (pow_pos hp_pos (n + 1)), Nat.div_eq_of_lt hs_lt, zero_add]
    · rw [Finset.mem_filter] at hu'
      ext
      have hcast :
          ((u' : ZMod (p ^ (n + 2))).val : ZMod (p ^ (n + 1))) = (u : ZMod (p ^ (n + 1))) := by
        rw [← hu'.2, ZMod.unitsMap_val, ZMod.cast_eq_val]
      have hmod : (u' : ZMod (p ^ (n + 2))).val % p ^ (n + 1) = s := by
        rw [← ZMod.val_natCast, hcast]
      have hdecomp : s + (u' : ZMod (p ^ (n + 2))).val / p ^ (n + 1) * p ^ (n + 1) =
          (u' : ZMod (p ^ (n + 2))).val := by
        linarith [Nat.div_add_mod (u' : ZMod (p ^ (n + 2))).val (p ^ (n + 1)),
          Nat.mul_comm ((u' : ZMod (p ^ (n + 2))).val / p ^ (n + 1)) (p ^ (n + 1)), hmod]
      rw [ZMod.coe_unitOfCoprime, hdecomp, ZMod.natCast_zmod_val]
    · rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (hlt_lift i (Finset.mem_range.mp hi))]
  rw [hlifts]
  apply hd_unit.mul_left_cancel
  apply h2_unit.mul_left_cancel
  rw [Finset.mul_sum, Finset.mul_sum]
  have hsum_ij :
      ∑ i ∈ Finset.range p,
          2 * ((d : O) * unregFiberWeight hd_cop hp χ (n + 1) (s + i * p ^ (n + 1))) =
        ∑ m ∈ Finset.range (d * p),
          2 * (((m / p : ℕ) : O) * χ ((s + m * p ^ (n + 1) : ℕ) : ZMod (d * p))) := by
    simp only [mul_d_unregFiberWeight, Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij' (fun ij ↦ ij.1 + p * ij.2.val)
      (fun m ↦ ⟨m % p, ⟨if m / p < d then m / p else 0, by
        split_ifs with hm
        · exact hm
        · exact hd_pos⟩⟩)
      (fun ij hij ↦ ?_)
      (fun m _ ↦
        Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp_pos), Finset.mem_univ _⟩)
      (fun ij hij ↦ ?_) (fun m hm ↦ ?_) (fun ij hij ↦ ?_)
    · have hi : ij.1 < p := Finset.mem_range.mp (Finset.mem_sigma.mp hij).1
      refine Finset.mem_range.mpr ?_
      calc
        ij.1 + p * ij.2.val < (ij.2.val + 1) * p := by linarith
        _ ≤ d * p := Nat.mul_le_mul_right p ij.2.isLt
    · have hi : ij.1 < p := Finset.mem_range.mp (Finset.mem_sigma.mp hij).1
      have hmod : (ij.1 + p * ij.2.val) % p = ij.1 := by
        rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
      have hdiv : (ij.1 + p * ij.2.val) / p = ij.2.val := by
        rw [Nat.add_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hi, add_zero]
      refine Sigma.ext hmod (heq_of_eq ?_)
      ext
      change (if (ij.1 + p * ij.2.val) / p < d then (ij.1 + p * ij.2.val) / p else 0) = ij.2.val
      rw [hdiv, ite_eq_left_iff.mpr (fun hnot ↦ absurd ij.2.isLt hnot)]
    · have hdiv_lt : m / p < d :=
        Nat.div_lt_of_lt_mul ((Finset.mem_range.mp hm).trans_eq (Nat.mul_comm d p))
      change m % p + p * (if m / p < d then m / p else 0) = m
      rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hdiv_lt hnot), Nat.add_comm, Nat.div_add_mod]
    · have hi : ij.1 < p := Finset.mem_range.mp (Finset.mem_sigma.mp hij).1
      have hdiv : (ij.1 + p * ij.2.val) / p = ij.2.val := by
        rw [Nat.add_comm, Nat.mul_add_div hp_pos, Nat.div_eq_of_lt hi, add_zero]
      have hexp : s + ij.1 * p ^ (n + 1) + ij.2.val * p ^ (n + 2) =
          s + (ij.1 + p * ij.2.val) * p ^ (n + 1) := by
        change s + ij.1 * p ^ (n + 1) + ij.2.val * (p ^ (n + 1) * p) = _
        ring
      rw [hdiv, hexp]
  have hsum_qj :
      ∑ m ∈ Finset.range (d * p),
          2 * (((m / p : ℕ) : O) * χ ((s + m * p ^ (n + 1) : ℕ) : ZMod (d * p))) =
        ∑ j : Fin d,
          (2 * ∑ q ∈ Finset.range p, (((j.val + d * q) / p : ℕ) : O)) *
            χ ((s + j.val * p ^ (n + 1) : ℕ) : ZMod (d * p)) := by
    have h1 :
        ∑ j : Fin d,
            (2 * ∑ q ∈ Finset.range p, (((j.val + d * q) / p : ℕ) : O)) *
              χ ((s + j.val * p ^ (n + 1) : ℕ) : ZMod (d * p)) =
          ∑ jq ∈ (Finset.univ : Finset (Fin d)).sigma (fun _ ↦ Finset.range p),
            2 * ((((jq.1.val + d * jq.2) / p : ℕ) : O) *
              χ ((s + (jq.1.val + d * jq.2) * p ^ (n + 1) : ℕ) : ZMod (d * p))) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hcast :
          ((s + (j.val + d * q) * p ^ (n + 1) : ℕ) : ZMod (d * p)) =
            ((s + j.val * p ^ (n + 1) : ℕ) : ZMod (d * p)) := by
        have hm :
            s + (j.val + d * q) * p ^ (n + 1) =
              (s + j.val * p ^ (n + 1)) + q * p ^ n * (d * p) := by
          change s + (j.val + d * q) * (p ^ n * p) =
            (s + j.val * (p ^ n * p)) + q * p ^ n * (d * p)
          ring
        rw [hm, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
      rw [hcast, mul_assoc]
    rw [h1]
    symm
    refine Finset.sum_nbij'
      (fun jq ↦ jq.1.val + d * jq.2)
      (fun m ↦ ⟨⟨m % d, Nat.mod_lt _ hd_pos⟩, m / d⟩)
      (fun jq hjq ↦ ?_)
      (fun m hm ↦ ?_)
      (fun jq _ ↦ ?_)
      (fun m _ ↦ by
        change m % d + d * (m / d) = m
        rw [Nat.add_comm, Nat.div_add_mod])
      (fun _ _ ↦ rfl)
    · rw [Finset.mem_sigma] at hjq
      have hq : jq.2 < p := Finset.mem_range.mp hjq.2
      refine Finset.mem_range.mpr ?_
      calc
        jq.1.val + d * jq.2 < d + d * jq.2 := Nat.add_lt_add_right jq.1.isLt _
        _ = d * (jq.2 + 1) := by ring
        _ ≤ d * p := Nat.mul_le_mul_left d hq
    · rw [Finset.mem_sigma]
      have hm_lt : m < d * p := Finset.mem_range.mp hm
      exact ⟨Finset.mem_univ _, Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hm_lt)⟩
    · refine Sigma.ext ?_ (heq_of_eq ?_)
      · ext
        change (jq.1.val + d * jq.2) % d = jq.1.val
        rw [Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt jq.1.isLt]
      · change (jq.1.val + d * jq.2) / d = jq.2
        rw [Nat.add_comm, Nat.mul_add_div hd_pos, Nat.div_eq_of_lt jq.1.isLt, add_zero]
  rw [hsum_ij, hsum_qj, mul_d_unregFiberWeight, Finset.mul_sum]
  have hfloor (j : Fin d) :
      2 * ∑ q ∈ Finset.range p, (((j.val + d * q) / p : ℕ) : O) =
        2 * (j.val : O) + ((d : O) - 1) * ((p : O) - 1) := by
    rw [← Nat.cast_sum]
    have hf := congrArg (Nat.cast (R := O)) (two_mul_sum_div_add_mul_eq j.val hd_cop)
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hp_pos, Nat.cast_one,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hp_pos,
      Nat.cast_one] at hf
    linear_combination hf
  simp only [hfloor, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_chi_lifts_eq_zero hd_cop hχd s n, mul_zero, add_zero, mul_assoc]

/-- Transition compatibility of `unregStickelbergerLevel` across all levels `m ≤ n`. -/
theorem levelTransition_unregStickelbergerLevel
    {p d m n : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχd : charModD hd_cop χ ≠ 1) (hmn : m ≤ n) :
    TauCeti.Iwasawa.levelTransition p O hmn
        (unregStickelbergerLevel hp2 hd_cop hp χ n) =
      unregStickelbergerLevel hp2 hd_cop hp χ m :=
  levelTransition_of_succ _ (levelTransition_succ_unregStickelbergerLevel hp2 hd_cop hp hχd) hmn

/-- The family `unregStickelbergerLevel` belongs to `TauCeti.Iwasawa.levelLimit p O`
when `χ_d ≠ 1`. -/
theorem unregStickelbergerLevel_mem_levelLimit
    {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχd : charModD hd_cop χ ≠ 1) :
    (fun n ↦ unregStickelbergerLevel hp2 hd_cop hp χ n) ∈ TauCeti.Iwasawa.levelLimit p O := by
  rw [TauCeti.Iwasawa.mem_levelLimit]
  intro m n hmn
  exact levelTransition_unregStickelbergerLevel hp2 hd_cop hp hχd hmn

/-- The parameter-free unregularized Stickelberger power series `F^{unreg}(χ, X) ∈ O⟦X⟧`. -/
noncomputable def unregStickelbergerSeries
    {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχd : charModD hd_cop χ ≠ 1) : O⟦X⟧ :=
  (TauCeti.Iwasawa.iwasawaCoordinateEquiv hp).symm
    ⟨fun n ↦ unregStickelbergerLevel hp2 hd_cop hp χ n,
      unregStickelbergerLevel_mem_levelLimit hp2 hd_cop hp hχd⟩

@[scoped simp]
theorem levelCoordinate_unregStickelbergerSeries
    {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχd : charModD hd_cop χ ≠ 1) (n : ℕ) :
    TauCeti.Iwasawa.levelCoordinate hp n (unregStickelbergerSeries hp2 hd_cop hp hχd) =
      unregStickelbergerLevel hp2 hd_cop hp χ n :=
  TauCeti.Iwasawa.levelCoordinate_iwasawaCoordinateEquiv_symm hp _ n

/-- Exact levelwise factorization `stickelbergerLevel = regularizerLevel * unregStickelbergerLevel`
whenever `gcd(d, p) = 1`, `gcd(c, d * p) = 1`, and `χ_d ≠ 1`. -/
theorem stickelbergerLevel_eq_regularizerLevel_mul_unreg
    {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχd : charModD hd_cop χ ≠ 1)
    {c : ℕ} (hc_dp : Nat.Coprime c (d * p)) (n : ℕ) :
    stickelbergerLevel hp2 hp χ (Nat.coprime_mul_iff_right.mp hc_dp).2 n =
      regularizerLevel hp2 χ (Nat.coprime_mul_iff_right.mp hc_dp).2 n *
        unregStickelbergerLevel hp2 hd_cop hp χ n := by
  have hp_prime : p.Prime := Fact.out
  have hp_pos : 0 < p := hp_prime.pos
  have hd_pos : 0 < d := NeZero.pos d
  set hc := (Nat.coprime_mul_iff_right.mp hc_dp).2
  have hc_d : Nat.Coprime c d := (Nat.coprime_mul_iff_right.mp hc_dp).1
  set P := p ^ (n + 1)
  have hP_pos : 0 < P := pow_pos hp_pos (n + 1)
  have : NeZero P := ⟨hP_pos.ne'⟩
  have : NeZero (d * P) := ⟨Nat.mul_ne_zero hd_pos.ne' hP_pos.ne'⟩
  set h2 := isUnit_two_of_mem_maximalIdeal hp2 hp
  set hd_unit := isUnit_natCast_of_coprime_of_mem_maximalIdeal hd_cop hp
  set uc : (ZMod P)ˣ := ZMod.unitOfCoprime c (hc.pow_right (n + 1))
  have hc_dP : Nat.Coprime c (d * P) :=
    Nat.coprime_mul_iff_right.mpr ⟨hc_d, hc.pow_right (n + 1)⟩
  have hlt_uP (u : (ZMod P)ˣ) (j : Fin d) : (u : ZMod P).val + j.val * P < d * P := by
    calc
      (u : ZMod P).val + j.val * P < P + j.val * P :=
        Nat.add_lt_add_right (u : ZMod P).val_lt _
      _ = (j.val + 1) * P := by ring
      _ ≤ d * P := Nat.mul_le_mul_right P j.isLt
  have hcop_modP (m : ℕ) (hm : m.Coprime p) : (m % P).Coprime P := by
    have h1 : (m % P).Coprime p := by
      have hdm := Nat.div_add_mod m P
      have hmul : P * (m / P) = (m / P * p ^ n) * p := by
        change p ^ (n + 1) * _ = _
        rw [pow_succ']
        ring
      have hm' : ((m % P) + (m / P * p ^ n) * p).Coprime p := by
        rw [Nat.add_comm, ← hmul, hdm]
        exact hm
      rw [Nat.coprime_comm] at hm' ⊢
      exact (Nat.coprime_add_mul_right_right p (m % P) (m / P * p ^ n)).mp hm'
    exact h1.pow_right (n + 1)
  have hgroup :
      stickelbergerLevel hp2 hp χ hc n =
        ∑ u : (ZMod P)ˣ,
          MonoidAlgebra.single (diamondProj hp2 n (uc * u))
            (∑ j : Fin d,
              χ ((c * ((u : ZMod P).val + j.val * P) : ℕ) : ZMod (d * p)) *
                regBernoulliWeight O h2 (d * P) c
                  (((u : ZMod P).val + j.val * P : ℕ) : ZMod (d * P))) := by
    rw [stickelbergerLevel]
    simp_rw [single_finset_sum]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_nbij'
      (fun uj ↦ ⟨(((uj.1 : ZMod P).val + uj.2.val * P : ℕ) : ZMod (d * P)), ?_⟩)
      (fun z ↦ ⟨ZMod.unitOfCoprime (z.1.val % P) (hcop_modP z.1.val z.2),
        ⟨z.1.val / P, Nat.div_lt_of_lt_mul (z.1.val_lt.trans_eq (Nat.mul_comm d P))⟩⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun uj _ ↦ ?_)
      (fun z _ ↦ ?_)
      (fun uj _ ↦ ?_)
    · rw [ZMod.val_natCast_of_lt (hlt_uP uj.1 uj.2)]
      have hu_cop : (uj.1 : ZMod P).val.Coprime p := by
        have hcP : (uj.1 : ZMod P).val.Coprime P :=
          (ZMod.isUnit_iff_coprime _ P).mp (by
            rw [ZMod.natCast_zmod_val]
            exact uj.1.isUnit)
        exact (Nat.coprime_pow_right_iff (Nat.succ_pos n) _ p).mp hcP
      have heq : (uj.1 : ZMod P).val + uj.2.val * P =
          (uj.1 : ZMod P).val + (uj.2.val * p ^ n) * p := by
        change _ + uj.2.val * p ^ (n + 1) = _
        rw [pow_succ']
        ring
      rw [heq, Nat.coprime_comm, Nat.coprime_add_mul_right_right]
      exact hu_cop.symm
    · apply Prod.ext
      · dsimp only
        ext
        rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (hlt_uP uj.1 uj.2),
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (uj.1 : ZMod P).val_lt,
          ZMod.natCast_zmod_val]
      · ext
        change (((uj.1 : ZMod P).val + uj.2.val * P : ℕ) : ZMod (d * P)).val / P = uj.2.val
        rw [ZMod.val_natCast_of_lt (hlt_uP uj.1 uj.2), Nat.add_mul_div_right _ _ hP_pos,
          Nat.div_eq_of_lt (uj.1 : ZMod P).val_lt, zero_add]
    · apply Subtype.ext
      dsimp only
      have hdiv_mod : z.1.val % P + z.1.val / P * P = z.1.val := by
        linarith [Nat.div_add_mod z.1.val P, Nat.mul_comm P (z.1.val / P)]
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (Nat.mod_lt _ hP_pos),
        hdiv_mod, ZMod.natCast_zmod_val]
    · congr 1
      · congr 1
        ext
        rw [coe_mulUnitModPow, Units.val_mul, ZMod.val_natCast_of_lt (hlt_uP uj.1 uj.2),
          Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
          ZMod.natCast_zmod_val, ZMod.coe_unitOfCoprime]
      · congr 2
        rw [ZMod.val_natCast_of_lt (hlt_uP uj.1 uj.2)]
  have hinner (u : (ZMod P)ˣ) :
      ∑ j : Fin d,
          χ ((c * ((u : ZMod P).val + j.val * P) : ℕ) : ZMod (d * p)) *
            regBernoulliWeight O h2 (d * P) c (((u : ZMod P).val + j.val * P : ℕ) : ZMod (d * P)) =
        unregFiberWeight hd_cop hp χ n ((uc * u : (ZMod P)ˣ) : ZMod P).val -
          (c : O) * χ (c : ZMod (d * p)) * unregFiberWeight hd_cop hp χ n (u : ZMod P).val := by
    set z₀ := (u : ZMod P).val
    set w₀ := ((uc * u : (ZMod P)ˣ) : ZMod P).val
    have hw₀ : w₀ = (c * z₀) % P := by
      have h1 : ((uc * u : (ZMod P)ˣ) : ZMod P) = ((c * z₀ : ℕ) : ZMod P) := by
        rw [Units.val_mul, ZMod.coe_unitOfCoprime, Nat.cast_mul, ZMod.natCast_zmod_val]
      exact (congrArg ZMod.val h1).trans (ZMod.val_natCast (n := P) (c * z₀))
    let jPrime (j : Fin d) : Fin d :=
      ⟨((c * (z₀ + j.val * P)) % (d * P)) / P,
        Nat.div_lt_of_lt_mul
          ((Nat.mod_lt _ (Nat.mul_pos hd_pos hP_pos)).trans_eq (Nat.mul_comm d P))⟩
    have hw_mod (j : Fin d) :
        (c * (z₀ + j.val * P)) % (d * P) = w₀ + (jPrime j).val * P := by
      set m := (c * (z₀ + j.val * P)) % (d * P)
      have hm_mod : m % P = w₀ := by
        have h1 : m % P = (c * (z₀ + j.val * P)) % P :=
          Nat.mod_mod_of_dvd _ (dvd_mul_left P d)
        rw [h1, Nat.mul_add, ← Nat.mul_assoc c j.val P, Nat.add_mul_mod_self_right, hw₀]
      have hdm := Nat.div_add_mod m P
      change m = w₀ + m / P * P
      linarith [Nat.mul_comm P (m / P)]
    have hdiv_id (j : Fin d) :
        -(d : O) * (((c * (z₀ + j.val * P)) / (d * P) : ℕ) : O) =
          -(((c * z₀) / P : ℕ) : O) + ((jPrime j).val : O) - (c : O) * (j.val : O) := by
      have heucl1 := Nat.div_add_mod (c * (z₀ + j.val * P)) (d * P)
      rw [hw_mod j] at heucl1
      have heucl2 := Nat.div_add_mod (c * z₀) P
      rw [← hw₀] at heucl2
      have hP_eq :
          P * (d * ((c * (z₀ + j.val * P)) / (d * P)) + (jPrime j).val) =
            P * ((c * z₀) / P + c * j.val) := by
        have h1 :
            d * P * ((c * (z₀ + j.val * P)) / (d * P)) + (w₀ + (jPrime j).val * P) =
              P * (d * ((c * (z₀ + j.val * P)) / (d * P)) + (jPrime j).val) + w₀ := by ring
        have h2 :
            P * ((c * z₀) / P) + w₀ + c * (j.val * P) =
              P * ((c * z₀) / P + c * j.val) + w₀ := by ring
        linarith [Nat.mul_add c z₀ (j.val * P)]
      have hnat_eq := Nat.eq_of_mul_eq_mul_left hP_pos hP_eq
      have hcast := congrArg (Nat.cast (R := O)) hnat_eq
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_mul] at hcast
      linear_combination -hcast
    have hbij_j :
        ∑ j : Fin d,
            ((jPrime j).val : O) *
              χ ((w₀ + (jPrime j).val * P : ℕ) : ZMod (d * p)) =
          ∑ j' : Fin d,
            (j'.val : O) * χ ((w₀ + j'.val * P : ℕ) : ZMod (d * p)) := by
      have hinj : Function.Injective jPrime := by
        intro j₁ j₂ hj
        have hmod_eq :
            (c * (z₀ + j₁.val * P)) % (d * P) = (c * (z₀ + j₂.val * P)) % (d * P) := by
          rw [hw_mod j₁, hw_mod j₂, hj]
        have hz_eq :
            (c : ZMod (d * P)) * ((z₀ + j₁.val * P : ℕ) : ZMod (d * P)) =
              (c : ZMod (d * P)) * ((z₀ + j₂.val * P : ℕ) : ZMod (d * P)) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, ← ZMod.natCast_mod _ (d * P), hmod_eq,
            ZMod.natCast_mod]
        have hcu : (c : ZMod (d * P)) = (ZMod.unitOfCoprime c hc_dP : ZMod (d * P)) :=
          (ZMod.coe_unitOfCoprime c hc_dP).symm
        rw [hcu] at hz_eq
        have hz_cancel := (ZMod.unitOfCoprime c hc_dP).isUnit.mul_left_cancel hz_eq
        have hv_eq := congrArg ZMod.val hz_cancel
        rw [ZMod.val_natCast_of_lt (hlt_uP u j₁), ZMod.val_natCast_of_lt (hlt_uP u j₂)] at hv_eq
        ext
        exact Nat.eq_of_mul_eq_mul_right hP_pos (Nat.add_left_cancel hv_eq)
      exact Fintype.sum_bijective jPrime (Finite.injective_iff_bijective.mp hinj) _ _ fun _ ↦ rfl
    apply hd_unit.mul_left_cancel
    apply h2.mul_left_cancel
    rw [mul_sub, mul_d_unregFiberWeight, ← mul_assoc (d : O), mul_comm (d : O) ((c : O) * _),
      mul_assoc ((c : O) * _), mul_d_unregFiberWeight, Finset.mul_sum, Finset.mul_sum]
    have hlhs :
        ∑ j : Fin d,
            2 * ((d : O) * (χ ((c * (z₀ + j.val * P) : ℕ) : ZMod (d * p)) *
              regBernoulliWeight O h2 (d * P) c ((z₀ + j.val * P : ℕ) : ZMod (d * P)))) =
          ∑ j : Fin d,
            χ ((c * (z₀ + j.val * P) : ℕ) : ZMod (d * p)) *
              (2 * (-(d : O) * (((c * (z₀ + j.val * P)) / (d * P) : ℕ) : O)) +
                (d : O) * ((c : O) - 1)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have htwo := two_mul_regBernoulliWeight h2 (d * P) c ((z₀ + j.val * P : ℕ) : ZMod (d * P))
      rw [ZMod.val_natCast_of_lt (hlt_uP u j)] at htwo
      linear_combination (d : O) * χ ((c * (z₀ + j.val * P) : ℕ) : ZMod (d * p)) * htwo
    rw [hlhs]
    simp only [hdiv_id]
    have hsum_zero :
        ∑ j : Fin d, χ ((c * (z₀ + j.val * P) : ℕ) : ZMod (d * p)) = 0 := by
      have h1 (j : Fin d) :
          χ ((c * (z₀ + j.val * P) : ℕ) : ZMod (d * p)) =
            χ (c : ZMod (d * p)) * χ ((z₀ + j.val * P : ℕ) : ZMod (d * p)) := by
        rw [Nat.cast_mul, map_mul]
      simp only [h1, ← Finset.mul_sum]
      change χ (c : ZMod (d * p)) *
          ∑ j : Fin d, χ ((z₀ + j.val * p ^ (n + 1) : ℕ) : ZMod (d * p)) = 0
      rw [sum_chi_lifts_eq_zero hd_cop hχd z₀ n, mul_zero]
    have hchi_w (j : Fin d) :
        χ ((c * (z₀ + j.val * P) : ℕ) : ZMod (d * p)) =
          χ ((w₀ + (jPrime j).val * P : ℕ) : ZMod (d * p)) := by
      rw [← hw_mod j]
      congr 1
      have hdvd_dp : d * p ∣ d * P := Nat.mul_dvd_mul_left d (dvd_pow_self p (Nat.succ_ne_zero n))
      have h1 : (((c * (z₀ + j.val * P)) % (d * P) : ℕ) : ZMod (d * P)) =
          ((c * (z₀ + j.val * P) : ℕ) : ZMod (d * P)) := ZMod.natCast_mod _ _
      have h2 := congrArg (ZMod.castHom hdvd_dp (ZMod (d * p))) h1
      simpa only [map_natCast] using h2.symm
    have hexpand :
        ∑ j : Fin d,
            χ ((c * (z₀ + j.val * P) : ℕ) : ZMod (d * p)) *
              (2 * (-(((c * z₀) / P : ℕ) : O) + ((jPrime j).val : O) - (c : O) * (j.val : O)) +
                (d : O) * ((c : O) - 1)) =
          ((-2 * (((c * z₀) / P : ℕ) : O) + (d : O) * ((c : O) - 1)) *
              ∑ j : Fin d, χ ((c * (z₀ + j.val * P) : ℕ) : ZMod (d * p))) +
            2 * (∑ j : Fin d,
              ((jPrime j).val : O) * χ ((w₀ + (jPrime j).val * P : ℕ) : ZMod (d * p))) -
            2 * ((c : O) * χ (c : ZMod (d * p)) *
              ∑ j : Fin d, (j.val : O) * χ ((z₀ + j.val * P : ℕ) : ZMod (d * p))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hc_mul :
          χ ((c * (z₀ + j.val * P) : ℕ) : ZMod (d * p)) =
            χ (c : ZMod (d * p)) * χ ((z₀ + j.val * P : ℕ) : ZMod (d * p)) := by
        rw [Nat.cast_mul, map_mul]
      linear_combination
        2 * ((jPrime j).val : O) * hchi_w j - 2 * (c : O) * (j.val : O) * hc_mul
    rw [hexpand, hsum_zero, mul_zero, zero_add, hbij_j, mul_sub]
  rw [hgroup]
  simp_rw [hinner, MonoidAlgebra.single_sub]
  rw [Finset.sum_sub_distrib, regularizerLevel, sub_mul, one_mul, unregStickelbergerLevel,
    Finset.mul_sum]
  congr 1
  · exact Fintype.sum_bijective (fun u ↦ uc * u) (Group.mulLeft_bijective uc) _ _ fun _ ↦ rfl
  · refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [MonoidAlgebra.single_mul_single, ← map_mul]

/-- Exact factorization `stickelbergerSeries = regularizerSeries * unregStickelbergerSeries`. -/
theorem stickelbergerSeries_eq_regularizerSeries_mul_unreg
    {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] [IsDomain O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχd : charModD hd_cop χ ≠ 1)
    {c : ℕ} (hc_dp : Nat.Coprime c (d * p)) :
    stickelbergerSeries hp2 hp χ (Nat.coprime_mul_iff_right.mp hc_dp).2 =
      regularizerSeries hp2 hp χ (Nat.coprime_mul_iff_right.mp hc_dp).2 *
        unregStickelbergerSeries hp2 hd_cop hp hχd := by
  apply TauCeti.Iwasawa.iwasawaCoordinate_injective hp
  ext n : 1
  rw [TauCeti.Iwasawa.iwasawaCoordinate_apply, map_mul, Pi.mul_apply,
    TauCeti.Iwasawa.iwasawaCoordinate_apply, TauCeti.Iwasawa.iwasawaCoordinate_apply,
    levelCoordinate_stickelbergerSeries, levelCoordinate_regularizerSeries,
    levelCoordinate_unregStickelbergerSeries]
  exact stickelbergerLevel_eq_regularizerLevel_mul_unreg hp2 hd_cop hp hχd hc_dp n

/-- Over a complete DVR `O`, whenever `regularizerSeries` has `μ = 0`, `stickelbergerSeries` and
`unregStickelbergerSeries` have the same `μ`-invariant. -/
theorem muInvariant_stickelbergerSeries_eq_unreg
    {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχd : charModD hd_cop χ ≠ 1)
    {c : ℕ} (hc_dp : Nat.Coprime c (d * p))
    (hμ : (regularizerSeries hp2 hp χ (Nat.coprime_mul_iff_right.mp hc_dp).2).muInvariant = 0) :
    (stickelbergerSeries hp2 hp χ (Nat.coprime_mul_iff_right.mp hc_dp).2).muInvariant =
      (unregStickelbergerSeries hp2 hd_cop hp hχd).muInvariant := by
  rw [stickelbergerSeries_eq_regularizerSeries_mul_unreg hp2 hd_cop hp hχd hc_dp,
    PowerSeries.muInvariant_mul, hμ, zero_add]

/-- Unconditional `μ`-invariant equality at `c = 1 + d * p`:
`(stickelbergerSeries ...).muInvariant = (unregStickelbergerSeries ...).muInvariant`. -/
theorem muInvariant_stickelbergerSeries_one_add_mul_prime_eq_unreg
    {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχd : charModD hd_cop χ ≠ 1) :
    (stickelbergerSeries hp2 hp χ (coprime_one_add_mul_prime d p)).muInvariant =
      (unregStickelbergerSeries hp2 hd_cop hp hχd).muInvariant := by
  have hc_dp : Nat.Coprime (1 + d * p) (d * p) := by
    have h1 : 1 + d * p = 1 + 1 * (d * p) := by ring
    rw [h1, Nat.coprime_comm, Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right (d * p)
  exact muInvariant_stickelbergerSeries_eq_unreg hp2 hd_cop hp hχd hc_dp
    (muInvariant_regularizerSeries_one_add_mul_prime hp2 hd_cop hp χ)

end CompositeUnregularized

/-! ### 3. Concrete Evaluation and Even-Parity Sharpness Counterexamples -/

section ConcreteAndSharpness

/-- The canonical `ℤ_[p]`-valued Teichmüller Dirichlet character modulo `1 * p`. -/
noncomputable def teichmullerMulChar (p : ℕ) [Fact p.Prime] : MulChar (ZMod (1 * p)) ℤ_[p] :=
  MulChar.ofUnitHom <|
    (teichmullerPadic p).comp (Units.map (ZMod.ringEquivCongr (one_mul p)).toRingHom.toMonoidHom)

/-- For an odd prime `p`, `teichmullerMulChar p` is odd (`ω_p(-1) = -1`). -/
theorem teichmullerMulChar_neg_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    teichmullerMulChar p (-1) = -1 := by
  have h1 : (-1 : ZMod (1 * p)) = ((-1 : (ZMod (1 * p))ˣ) : ZMod (1 * p)) := by simp
  have hneg :
      Units.map (ZMod.ringEquivCongr (one_mul p)).toRingHom.toMonoidHom
        (-1 : (ZMod (1 * p))ˣ) = -1 := by
    ext
    simp
  rw [h1, teichmullerMulChar, MulChar.ofUnitHom_coe, MonoidHom.comp_apply, hneg,
    teichmullerPadic_neg_one hp2, Units.val_neg, Units.val_one]

/-- For an odd prime `p`, `teichmullerMulChar p` is nontrivial (`ω_p ≠ 1`). -/
theorem teichmullerMulChar_ne_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    teichmullerMulChar p ≠ 1 := by
  intro h1
  have hneg := congrArg (fun χ : MulChar (ZMod (1 * p)) ℤ_[p] ↦ χ (-1)) h1
  rw [teichmullerMulChar_neg_one hp2, MulChar.one_apply isUnit_one.neg] at hneg
  exact absurd hneg (by norm_num)

/-- The uniformizer cast `(p : ℤ_[p])` belongs to `maximalIdeal ℤ_[p]`. -/
theorem prime_mem_maximalIdeal_padicInt (p : ℕ) [Fact p.Prime] :
    (p : ℤ_[p]) ∈ maximalIdeal ℤ_[p] :=
  (mem_maximalIdeal _).mpr PadicInt.p_nonunit

/-- Concrete evaluation at `p = 3, d = 1, c = 2` over `ℤ_[3]`: `F_2(ω_3, 0) = -1`. -/
theorem constantCoeff_stickelbergerSeries_three :
    constantCoeff
        (stickelbergerSeries (by decide : (3 : ℕ) ≠ 2) (prime_mem_maximalIdeal_padicInt 3)
          (teichmullerMulChar 3) (by decide : Nat.Coprime 2 3)) =
      -1 := by
  rw [constantCoeff_stickelbergerSeries]
  set h2 := isUnit_two_of_mem_maximalIdeal (by decide : (3 : ℕ) ≠ 2)
    (prime_mem_maximalIdeal_padicInt 3)
  have hfilter :
      Finset.univ.filter (fun z : ZMod (1 * 3) ↦ z.val.Coprime 3) = {1, 2} := by
    ext z
    revert z
    decide
  rw [hfilter, Finset.sum_pair (by decide : (1 : ZMod (1 * 3)) ≠ 2)]
  have hval1 : (1 : ZMod (1 * 3)).val = 1 := rfl
  have hval2 : (2 : ZMod (1 * 3)).val = 2 := rfl
  have hω2 : teichmullerMulChar 3 ((2 * 1 : ℕ) : ZMod (1 * 3)) = -1 := by
    have heq : ((2 * 1 : ℕ) : ZMod (1 * 3)) = -1 := by decide
    rw [heq, teichmullerMulChar_neg_one (by decide)]
  have hω4 : teichmullerMulChar 3 ((2 * 2 : ℕ) : ZMod (1 * 3)) = 1 := by
    have heq : ((2 * 2 : ℕ) : ZMod (1 * 3)) = 1 := by decide
    rw [heq, MulChar.map_one]
  rw [hval1, hval2, hω2, hω4]
  apply h2.mul_left_cancel
  rw [mul_add, mul_left_comm (2 : ℤ_[3]) (-1), two_mul_regBernoulliWeight,
    mul_left_comm (2 : ℤ_[3]) 1, two_mul_regBernoulliWeight, hval1, hval2]
  norm_num

/-- Concrete `μ = 0` evaluation at `p = 3, d = 1, c = 2` over `ℤ_[3]`. -/
theorem muInvariant_stickelbergerSeries_three :
    (stickelbergerSeries (by decide : (3 : ℕ) ≠ 2) (prime_mem_maximalIdeal_padicInt 3)
        (teichmullerMulChar 3) (by decide : Nat.Coprime 2 3)).muInvariant = 0 := by
  refine PowerSeries.muInvariant_eq_zero_of_isUnit ?_
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_stickelbergerSeries_three]
  exact isUnit_one.neg

/-- Sharpness of odd parity (`stickelbergerLevel`): for any even character `χ (-1) = 1`,
`stickelbergerLevel` vanishes at every level `n`. -/
theorem stickelbergerLevel_eq_zero_of_even {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsLocalRing O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχ_even : χ (-1) = 1) {c : ℕ} (hc : Nat.Coprime c p)
    (n : ℕ) :
    stickelbergerLevel hp2 hp χ hc n = 0 := by
  have hp_prime : p.Prime := Fact.out
  set M := d * p ^ (n + 1)
  have hM_pos : 0 < M := Nat.mul_pos (NeZero.pos d) (pow_pos hp_prime.pos (n + 1))
  have : NeZero M := ⟨hM_pos.ne'⟩
  set h2 := isUnit_two_of_mem_maximalIdeal hp2 hp
  have hz_pos {z : ZMod M} (hz : z.val.Coprime p) : 0 < z.val :=
    Nat.pos_of_ne_zero fun h0 ↦ hp_prime.ne_one ((Nat.coprime_zero_left p).mp (h0 ▸ hz))
  have hz_ne {z : ZMod M} (hz : z.val.Coprime p) : z ≠ 0 :=
    fun h0 ↦ (hz_pos hz).ne' (by rw [h0, ZMod.val_zero])
  have hneg_cop {z : ZMod M} (hz : z.val.Coprime p) : (-z).val.Coprime p := by
    rw [ZMod.neg_val, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (hz_ne hz))]
    have hdvd_p : p ∣ M := dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero n)) d
    have hM0_p : (M : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff M p).mpr hdvd_p
    have hcast : ((M - z.val : ℕ) : ZMod p) = -(z.val : ZMod p) := by
      rw [Nat.cast_sub z.val_lt.le, hM0_p, zero_sub]
    rw [← ZMod.isUnit_iff_coprime, hcast, IsUnit.neg_iff, ZMod.isUnit_iff_coprime]
    exact hz
  let negSub : {z : ZMod M // z.val.Coprime p} ≃ {z : ZMod M // z.val.Coprime p} :=
    ⟨fun z ↦ ⟨-z.1, hneg_cop z.2⟩, fun z ↦ ⟨-z.1, hneg_cop z.2⟩,
      fun z ↦ Subtype.ext (neg_neg z.1), fun z ↦ Subtype.ext (neg_neg z.1)⟩
  have hsum_neg :
      stickelbergerLevel hp2 hp χ hc n =
        ∑ z : {z : ZMod M // z.val.Coprime p},
          MonoidAlgebra.single (diamondProj hp2 n (mulUnitModPow hc n z.1 z.2))
            (χ ((c * z.1.val : ℕ) : ZMod (d * p)) * regBernoulliWeight O h2 M c (-z.1)) := by
    rw [stickelbergerLevel]
    symm
    refine Fintype.sum_equiv negSub _ _ fun z ↦ ?_
    have hneg_val : (-z.1).val = M - z.1.val := by
      rw [ZMod.neg_val, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (hz_ne z.2))]
    have hunit_neg : mulUnitModPow hc n (-z.1) (hneg_cop z.2) = -mulUnitModPow hc n z.1 z.2 := by
      ext
      rw [coe_mulUnitModPow, Units.val_neg, coe_mulUnitModPow, hneg_val,
        Nat.cast_sub z.1.val_lt.le,
        (ZMod.natCast_eq_zero_iff M (p ^ (n + 1))).mpr (dvd_mul_left _ _), zero_sub, mul_neg]
    have hproj_neg :
        diamondProj hp2 n (mulUnitModPow hc n (-z.1) (hneg_cop z.2)) =
          diamondProj hp2 n (mulUnitModPow hc n z.1 z.2) := by
      rw [hunit_neg, ← neg_one_mul, map_mul, diamondProj_neg_one, one_mul]
    have hchar_neg :
        χ ((c * (-z.1).val : ℕ) : ZMod (d * p)) = χ ((c * z.1.val : ℕ) : ZMod (d * p)) := by
      have hM_dp : (M : ZMod (d * p)) = 0 :=
        (ZMod.natCast_eq_zero_iff M (d * p)).mpr
          (Nat.mul_dvd_mul_left d (dvd_pow_self p (Nat.succ_ne_zero n)))
      have hcast :
          ((c * (-z.1).val : ℕ) : ZMod (d * p)) =
            (-1 : ZMod (d * p)) * ((c * z.1.val : ℕ) : ZMod (d * p)) := by
        rw [hneg_val, Nat.cast_mul, Nat.cast_sub z.1.val_lt.le, hM_dp, zero_sub, Nat.cast_mul]
        ring
      rw [hcast, map_mul, hχ_even, one_mul]
    change MonoidAlgebra.single (diamondProj hp2 n (mulUnitModPow hc n z.1 z.2))
        (χ ((c * z.1.val : ℕ) : ZMod (d * p)) * regBernoulliWeight O h2 M c (-z.1)) =
      MonoidAlgebra.single (diamondProj hp2 n (mulUnitModPow hc n (-z.1) (hneg_cop z.2)))
        (χ ((c * (-z.1).val : ℕ) : ZMod (d * p)) * regBernoulliWeight O h2 M c (-z.1))
    rw [hproj_neg, hchar_neg]
  have htwo : (2 : O) • stickelbergerLevel hp2 hp χ hc n = 0 := by
    rw [two_smul]
    nth_rewrite 2 [hsum_neg]
    rw [stickelbergerLevel, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [← MonoidAlgebra.single_add, ← mul_add]
    have hndvd : ¬ M ∣ c * z.1.val := fun hdvd_M ↦
      Nat.not_coprime_of_dvd_of_dvd hp_prime.one_lt
        ((dvd_mul_of_dvd_right (dvd_pow_self p (Nat.succ_ne_zero n)) d).trans hdvd_M) dvd_rfl
        (Nat.coprime_mul_iff_left.mpr ⟨hc, z.2⟩)
    rw [regBernoulliWeight_add_neg h2 c (hz_pos z.2) hndvd, mul_zero, MonoidAlgebra.single_zero]
  have hunit_smul := congrArg ((↑h2.unit⁻¹ : O) • ·) htwo
  rwa [smul_smul, IsUnit.val_inv_mul h2, one_smul, smul_zero] at hunit_smul

/-- Sharpness of odd parity (`stickelbergerSeries`): for any even character `χ (-1) = 1`,
`stickelbergerSeries` vanishes identically. -/
theorem stickelbergerSeries_eq_zero_of_even {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2)
    {O : Type*} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχ_even : χ (-1) = 1) {c : ℕ} (hc : Nat.Coprime c p) :
    stickelbergerSeries hp2 hp χ hc = 0 := by
  apply TauCeti.Iwasawa.iwasawaCoordinate_injective hp
  ext n : 1
  rw [TauCeti.Iwasawa.iwasawaCoordinate_apply, map_zero, Pi.zero_apply,
    levelCoordinate_stickelbergerSeries, stickelbergerLevel_eq_zero_of_even hp2 hp hχ_even hc n]

/-- Sharpness of odd parity (`unregStickelbergerSeries`): over a complete DVR `O`, for any even
character `χ (-1) = 1` with `χ_d ≠ 1`, `unregStickelbergerSeries` vanishes identically. -/
theorem unregStickelbergerSeries_eq_zero_of_even
    {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχ_even : χ (-1) = 1) (hχd : charModD hd_cop χ ≠ 1) :
    unregStickelbergerSeries hp2 hd_cop hp hχd = 0 := by
  have hc_dp : Nat.Coprime (1 + d * p) (d * p) := by
    have h1 : 1 + d * p = 1 + 1 * (d * p) := by ring
    rw [h1, Nat.coprime_comm, Nat.coprime_add_mul_right_right]
    exact Nat.coprime_one_right (d * p)
  have hfact := stickelbergerSeries_eq_regularizerSeries_mul_unreg hp2 hd_cop hp hχd hc_dp
  rw [stickelbergerSeries_eq_zero_of_even hp2 hp hχ_even] at hfact
  have hR_ne :
      regularizerSeries hp2 hp χ (Nat.coprime_mul_iff_right.mp hc_dp).2 ≠ 0 := by
    intro h0
    have hμ := muInvariant_regularizerSeries_one_add_mul_prime hp2 hd_cop hp χ
    have hsub :
        regularizerSeries hp2 hp χ (coprime_one_add_mul_prime d p) =
          regularizerSeries hp2 hp χ (Nat.coprime_mul_iff_right.mp hc_dp).2 := rfl
    rw [hsub, h0, PowerSeries.muInvariant_zero] at hμ
    exact WithTop.top_ne_zero hμ
  exact (mul_eq_zero.mp hfact.symm).resolve_left hR_ne

/-- Sharpness of odd parity (`unregStickelbergerLevel`): over a complete DVR `O`, for any even
character `χ (-1) = 1` with `χ_d ≠ 1`, `unregStickelbergerLevel` vanishes at every level `n`. -/
theorem unregStickelbergerLevel_eq_zero_of_even
    {p d : ℕ} [Fact p.Prime] [NeZero d] (hp2 : p ≠ 2) (hd_cop : Nat.Coprime d p)
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] (hp : (p : O) ∈ maximalIdeal O)
    {χ : MulChar (ZMod (d * p)) O} (hχ_even : χ (-1) = 1) (hχd : charModD hd_cop χ ≠ 1)
    (n : ℕ) :
    unregStickelbergerLevel hp2 hd_cop hp χ n = 0 := by
  rw [← levelCoordinate_unregStickelbergerSeries hp2 hd_cop hp hχd n,
    unregStickelbergerSeries_eq_zero_of_even hp2 hd_cop hp hχ_even hχd, map_zero]

/-- Concrete sharpness counterexample at `p = 5, d = 1`: the nontrivial even quadratic character
`ψ_5 = ω_5 ^ 2` satisfies `ψ_5 ≠ 1` and `ψ_5 (-1) = 1`, yet `stickelbergerSeries = 0` and
`muInvariant = ⊤`. -/
theorem nontrivial_even_conductor_five_sharpness :
    ∃ (hp5 : Fact (Nat.Prime 5)) (ψ₅ : @MulChar (ZMod (1 * 5)) _ (@PadicInt 5 hp5) _),
      ψ₅ ≠ 1 ∧ ψ₅ (-1) = 1 ∧
        @stickelbergerSeries 5 1 hp5 inferInstance (by decide) (@PadicInt 5 hp5) _ _ _ _
          (@prime_mem_maximalIdeal_padicInt 5 hp5) ψ₅ 2 (by decide) = 0 ∧
        (@stickelbergerSeries 5 1 hp5 inferInstance (by decide) (@PadicInt 5 hp5) _ _ _ _
          (@prime_mem_maximalIdeal_padicInt 5 hp5) ψ₅ 2 (by decide)).muInvariant = ⊤ := by
  have h4_ne_1 : ((2 : ZMod 5) ^ 2) ≠ (1 : ZMod 5) := by decide
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  let ψ₅ : MulChar (ZMod (1 * 5)) ℤ_[5] := teichmullerMulChar 5 ^ 2
  have hne : ψ₅ ≠ 1 := by
    intro h1
    have h2 := congrArg (fun χ : MulChar (ZMod (1 * 5)) ℤ_[5] ↦ χ (2 : ZMod (1 * 5))) h1
    have hc25 : Nat.Coprime 2 (1 * 5) := by decide
    have hu2 : IsUnit (2 : ZMod (1 * 5)) :=
      (ZMod.isUnit_iff_coprime 2 (1 * 5)).mpr hc25
    rw [MulChar.one_apply hu2, MulChar.pow_apply' _ two_ne_zero] at h2
    have hmod5 := congrArg PadicInt.toZMod h2
    have ht2 : PadicInt.toZMod (teichmullerMulChar 5 (2 : ZMod (1 * 5))) = 2 := by
      have hu2' : (2 : ZMod (1 * 5)) = (ZMod.unitOfCoprime 2 hc25 : ZMod (1 * 5)) :=
        (ZMod.coe_unitOfCoprime 2 hc25).symm
      have happ := congrArg (teichmullerMulChar 5) hu2'
      rw [happ, teichmullerMulChar, MulChar.ofUnitHom_coe, MonoidHom.comp_apply,
        toZMod_teichmullerPadic, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
        ZMod.coe_unitOfCoprime]
      exact map_natCast (ZMod.ringEquivCongr (one_mul 5)).toRingHom 2
    rw [map_pow, ht2, map_one] at hmod5
    exact h4_ne_1 hmod5
  have heven : ψ₅ (-1) = 1 := by
    rw [MulChar.pow_apply' _ two_ne_zero, teichmullerMulChar_neg_one (by decide)]
    ring
  have hzero :
      stickelbergerSeries (by decide : (5 : ℕ) ≠ 2) (prime_mem_maximalIdeal_padicInt 5) ψ₅
        (by decide : Nat.Coprime 2 5) = 0 :=
    stickelbergerSeries_eq_zero_of_even (by decide) (prime_mem_maximalIdeal_padicInt 5) heven
      (by decide)
  exact ⟨hp5, ψ₅, hne, heven, hzero, by rw [hzero, PowerSeries.muInvariant_zero]⟩

end ConcreteAndSharpness

end Iwasawa.DigitMuVanishing
