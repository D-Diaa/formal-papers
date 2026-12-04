module
public import PaperLib.RepresentationTheory.PadicGroups.RankinEpsilonTwist
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.GroupTheory.Exponent
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
public import TauCeti.Data.ZMod.MulCastHom
/-!
# Congruence Stationary Phase and All-Rank Twisted Epsilon-Factor Stability
Finite-ring Pontryagin self-duality and Gauss-sum norm primitivity over $\mathbb{Z}/p^k\mathbb{Z}$,
Lamprecht's logarithmic congruence expansion and stationary-phase factorization of twisted Gauss
sums for $2 r \le k$, all-rank twisted Rankin--Selberg conductor, Euler-factor, epsilon-factor, and
gamma-factor stability above the ramification threshold $B(\pi)$, and three explicit sharpness
counterexamples under standard Lean axioms.
-/
@[expose] public section
namespace RepresentationTheory.PadicGroups.DeepTwistMonomial
open Finset RepresentationTheory.PadicGroups.RankinEpsilonTwist
open scoped SmoothQuasiChar AdditiveShiftChar IsobaricConstituent IsobaricRep
/-! ### 1. Primitive Congruence Characters, Gauss-Sum Norms, and Imprimitive Collapse -/
section CongruenceGaussSums
/-- Pontryagin self-duality on $\mathbb{Z}/N\mathbb{Z}$: for any primitive complex additive
character $\psi_0$, the multiplicative shift map $a \mapsto \psi_{0, a}$ is bijective. -/
theorem addChar_mulShift_bijective {N : ℕ} [NeZero N]
    {ψ₀ : AddChar (ZMod N) ℂ} (hψ₀ : ψ₀.IsPrimitive) : Function.Bijective ψ₀.mulShift := by
  refine ⟨AddChar.to_mulShift_inj_of_isPrimitive hψ₀, fun φ ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  have hrow_zero : ∀ a : ZMod N, ∑ x : ZMod N, φ x * ψ₀ (x * (-a)) = 0 := by
    intro a
    have hne : φ * (ψ₀.mulShift a)⁻¹ ≠ 1 := fun heq ↦ hnot a (eq_of_mul_inv_eq_one heq).symm
    rw [← AddChar.sum_eq_zero_of_ne_one hne]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_apply, AddChar.inv_apply, AddChar.mulShift_apply]
    exact congrArg (φ x * ψ₀ ·) (by ring)
  have hdouble : ∑ a : ZMod N, ∑ x : ZMod N, φ x * ψ₀ (x * (-a)) = 0 :=
    Finset.sum_eq_zero fun a _ ↦ hrow_zero a
  rw [Finset.sum_comm] at hdouble
  have hinner : (∑ x : ZMod N, ∑ a : ZMod N, φ x * ψ₀ (x * (-a))) = (N : ℂ) := by
    have hstep : ∀ x : ZMod N,
        (∑ a : ZMod N, φ x * ψ₀ (x * (-a))) =
          φ x * (if -x = 0 then (Fintype.card (ZMod N) : ℂ) else 0) := by
      intro x
      rw [← Finset.mul_sum]
      congr 1
      have hrew : (∑ a : ZMod N, ψ₀ (x * (-a))) = ∑ a : ZMod N, ψ₀ (a * (-x)) :=
        Finset.sum_congr rfl fun a _ ↦ congrArg ψ₀ (by ring)
      rw [hrew, AddChar.sum_mulShift (-x) hψ₀, Nat.cast_ite, Nat.cast_zero]
    simp only [hstep, neg_eq_zero, ZMod.card N, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ (0 : ZMod N)]
    simp [AddChar.map_zero_eq_one]
  rw [hinner] at hdouble
  exact Nat.cast_ne_zero.mpr (NeZero.ne N) hdouble
/-- For a primitive additive character $\psi_0$ on $\mathbb{Z}/N\mathbb{Z}$, $\psi_{0, a}$ is
primitive if and only if $a$ is a unit. -/
theorem isPrimitive_mulShift_iff_isUnit {N : ℕ} [NeZero N]
    {ψ₀ : AddChar (ZMod N) ℂ} (hψ₀ : ψ₀.IsPrimitive) (a : ZMod N) :
    (ψ₀.mulShift a).IsPrimitive ↔ IsUnit a := by
  refine ⟨fun hprim ↦ ?_, ?_⟩
  · by_contra ha
    exact (AddChar.not_isPrimitive_mulShift ψ₀ ha) hprim
  · rintro ⟨u, rfl⟩
    apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero N
    intro x hx
    rw [AddChar.mulShift_apply] at hx
    exact (Units.mul_right_eq_zero u).mp ((AddChar.IsPrimitive.zmod_char_eq_one_iff N hψ₀ _).mp hx)
/-- For any primitive Dirichlet character $\chi$ and primitive additive character $\psi_0$ modulo
$p^k$, the squared Gauss-sum norm equals $\lvert \tau(\chi, \psi_0) \rvert^2 = p^k$. -/
theorem norm_sq_gaussSum_eq_pow_of_isPrimitive {p k : ℕ} [Fact p.Prime]
    {χ : DirichletCharacter ℂ (p ^ k)} (hχ : χ.IsPrimitive)
    {ψ₀ : AddChar (ZMod (p ^ k)) ℂ} (hψ₀ : ψ₀.IsPrimitive) : ‖gaussSum χ ψ₀‖ ^ 2 = (p : ℝ) ^ k := by
  rw [DirichletCharacter.IsPrimitive.norm_gaussSum hχ hψ₀,
    Real.sq_sqrt (Nat.cast_nonneg _), Nat.cast_pow]
/-- Congruence shift homomorphism $\iota_{r, k} \colon \mathbb{Z}/p^r\mathbb{Z} \to+
\mathbb{Z}/p^k\mathbb{Z}$ sending $w \mapsto p^{k-r} w$ for $r \le k$. -/
def congruenceShift (p r k : ℕ) (hrk : r ≤ k) : ZMod (p ^ r) →+ ZMod (p ^ k) :=
  ZMod.mulCastHom (p ^ (k - r)) (by rw [← pow_add, Nat.add_sub_of_le hrk])
private theorem congruenceShift_apply (p r k : ℕ) (hrk : r ≤ k) (w : ZMod (p ^ r)) :
    congruenceShift p r k hrk w =
      ZMod.mulCastHom (p ^ (k - r)) (by rw [← pow_add, Nat.add_sub_of_le hrk]) w := rfl
private theorem congruenceShift_injective {p r k : ℕ} [Fact p.Prime] (hrk : r ≤ k) :
    Function.Injective (congruenceShift p r k hrk) :=
  ZMod.mulCastHom_injective (p ^ (k - r)) (by rw [← pow_add, Nat.add_sub_of_le hrk])
    (pow_ne_zero (k - r) (Fact.out : p.Prime).ne_zero)
private theorem congruenceShift_mul_eq_zero {p r k : ℕ} (hrk : r ≤ k) (h2r : 2 * r ≤ k)
    (w₁ w₂ : ZMod (p ^ r)) : congruenceShift p r k hrk w₁ * congruenceShift p r k hrk w₂ = 0 := by
  rw [congruenceShift_apply, congruenceShift_apply, ZMod.mulCastHom_apply, ZMod.mulCastHom_apply]
  have hpow : ((p ^ (k - r) : ℕ) : ZMod (p ^ k)) * ((p ^ (k - r) : ℕ) : ZMod (p ^ k)) = 0 := by
    rw [← Nat.cast_mul, ← pow_add]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow p (by omega : k ≤ (k - r) + (k - r)))
  calc
    (w₁.cast : ZMod (p ^ k)) * (p ^ (k - r) : ℕ) *
        ((w₂.cast : ZMod (p ^ k)) * (p ^ (k - r) : ℕ)) =
      (w₁.cast : ZMod (p ^ k)) * (w₂.cast : ZMod (p ^ k)) *
        (((p ^ (k - r) : ℕ) : ZMod (p ^ k)) * ((p ^ (k - r) : ℕ) : ZMod (p ^ k))) := by ring
    _ = 0 := by rw [hpow, mul_zero]
private theorem one_add_congruenceShift_mul {p r k : ℕ} (hrk : r ≤ k) (h2r : 2 * r ≤ k)
    (w₁ w₂ : ZMod (p ^ r)) :
    (1 + congruenceShift p r k hrk w₁) * (1 + congruenceShift p r k hrk w₂) =
      1 + congruenceShift p r k hrk (w₁ + w₂) := by
  rw [map_add]
  linear_combination congruenceShift_mul_eq_zero hrk h2r w₁ w₂
private def congruenceUnit {p r k : ℕ} (hrk : r ≤ k) (h2r : 2 * r ≤ k)
    (w : ZMod (p ^ r)) : (ZMod (p ^ k))ˣ where
  val := 1 + congruenceShift p r k hrk w
  inv := 1 + congruenceShift p r k hrk (-w)
  val_inv := by rw [one_add_congruenceShift_mul hrk h2r w (-w), add_neg_cancel, map_zero, add_zero]
  inv_val := by rw [one_add_congruenceShift_mul hrk h2r (-w) w, neg_add_cancel, map_zero, add_zero]
private theorem mulRight_unit_bijective {R : Type*} [Monoid R] (u : Rˣ) :
    Function.Bijective (fun x : R ↦ x * (u : R)) := by
  refine ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨y * ((u⁻¹ : Rˣ) : R), ?_⟩⟩
  · simpa [mul_assoc] using congrArg (· * ((u⁻¹ : Rˣ) : R)) hxy
  · dsimp
    rw [mul_assoc, Units.inv_mul, mul_one]
private theorem unitsMap_congruenceUnit_eq_one {p r k : ℕ}
    (hrk : r ≤ k) (h2r : 2 * r ≤ k) {m : ℕ} (hm : m ≤ k - r) (w : ZMod (p ^ r)) :
    ZMod.unitsMap (Nat.pow_dvd_pow p (le_trans hm (Nat.sub_le k r)))
      (congruenceUnit hrk h2r w) = 1 := by
  ext
  rw [ZMod.unitsMap_val, Units.val_one]
  change ((1 + congruenceShift p r k hrk w).cast : ZMod (p ^ m)) = 1
  rw [← ZMod.castHom_apply (h := Nat.pow_dvd_pow p (le_trans hm (Nat.sub_le k r))),
    map_add, map_one, congruenceShift_apply, ZMod.mulCastHom_apply, map_mul, map_natCast,
    (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow p hm), mul_zero, add_zero]
/-- For every $k \ge 2$, any imprimitive Dirichlet character $\chi$ modulo $p^k$ has vanishing Gauss
sum $\tau(\chi, \psi_0) = 0$ against every primitive additive character $\psi_0$. -/
theorem gaussSum_zero_of_imprimitive_two_le {p k : ℕ} [Fact p.Prime]
    (hk : 2 ≤ k) {χ : DirichletCharacter ℂ (p ^ k)} (hnot : ¬ χ.IsPrimitive)
    {ψ₀ : AddChar (ZMod (p ^ k)) ℂ} (hψ₀ : ψ₀.IsPrimitive) : gaussSum χ ψ₀ = 0 := by
  have hp_prime : p.Prime := Fact.out
  have h1k : 1 ≤ k := by omega
  have h2k : 2 * 1 ≤ k := by omega
  have hdvd_pred : χ.conductor ∣ p ^ (k - 1) := by
    rcases (Nat.dvd_prime_pow hp_prime).mp χ.conductor_dvd_level with ⟨j, hj_le, hj_eq⟩
    have hj_ne : j ≠ k := fun hjk ↦
      hnot ((DirichletCharacter.isPrimitive_def χ).mpr (hj_eq.trans (congrArg _ hjk)))
    exact hj_eq ▸ Nat.pow_dvd_pow p (by omega : j ≤ k - 1)
  have hft : χ.FactorsThrough (p ^ (k - 1)) :=
    DirichletCharacter.FactorsThrough.mono χ χ.factorsThrough_conductor
      hdvd_pred (Nat.pow_dvd_pow p (Nat.sub_le k 1))
  have hker :=
    (DirichletCharacter.factorsThrough_iff_ker_unitsMap
      (Nat.pow_dvd_pow p (Nat.sub_le k 1))).mp hft
  have hχ_unit_one : ∀ t : ZMod (p ^ 1), χ (congruenceUnit h1k h2k t : ZMod (p ^ k)) = 1 := by
    intro t
    have hmem : congruenceUnit h1k h2k t ∈
        (ZMod.unitsMap (Nat.pow_dvd_pow p (Nat.sub_le k 1))).ker :=
      unitsMap_congruenceUnit_eq_one h1k h2k le_rfl t
    simpa [MulChar.coe_toUnitHom] using congrArg (fun z : ℂˣ ↦ (z : ℂ)) (hker hmem)
  have hshift_eq : ∀ t : ZMod (p ^ 1),
      gaussSum χ ψ₀ =
        ∑ x : ZMod (p ^ k), χ x * ψ₀ x * ψ₀ (x * congruenceShift p 1 k h1k t) := by
    intro t
    change (∑ y : ZMod (p ^ k), χ y * ψ₀ y) = _
    rw [← Function.Bijective.sum_comp (mulRight_unit_bijective (congruenceUnit h1k h2k t))
      (fun y ↦ χ y * ψ₀ y)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change χ (x * (congruenceUnit h1k h2k t : ZMod (p ^ k))) *
        ψ₀ (x * (congruenceUnit h1k h2k t : ZMod (p ^ k))) = _
    rw [map_mul, hχ_unit_one t, mul_one]
    have hexpand : x * (congruenceUnit h1k h2k t : ZMod (p ^ k)) =
        x + x * congruenceShift p 1 k h1k t := by
      change x * (1 + congruenceShift p 1 k h1k t) = x + x * congruenceShift p 1 k h1k t
      ring
    rw [hexpand, AddChar.map_add_eq_mul, mul_assoc]
  have hsum_t : (p ^ 1 : ℂ) * gaussSum χ ψ₀ =
      ∑ x : ZMod (p ^ k), χ x * ψ₀ x *
        ∑ t : ZMod (p ^ 1), ψ₀ (x * congruenceShift p 1 k h1k t) := by
    have lhs_eq : (∑ _ : ZMod (p ^ 1), gaussSum χ ψ₀) = (p ^ 1 : ℂ) * gaussSum χ ψ₀ := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card (p ^ 1), nsmul_eq_mul, Nat.cast_pow]
    rw [← lhs_eq, Finset.sum_congr rfl (fun t _ ↦ hshift_eq t), Finset.sum_comm]
    exact Finset.sum_congr rfl (fun x _ ↦ (Finset.mul_sum _ _ _).symm)
  have hrhs_zero : (∑ x : ZMod (p ^ k), χ x * ψ₀ x *
      ∑ t : ZMod (p ^ 1), ψ₀ (x * congruenceShift p 1 k h1k t)) = 0 := by
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : IsUnit x
    · rcases hx with ⟨ux, rfl⟩
      let φx : AddChar (ZMod (p ^ 1)) ℂ :=
        { toFun := fun t ↦ ψ₀ ((ux : ZMod (p ^ k)) * congruenceShift p 1 k h1k t)
          map_zero_eq_one' := by simp [AddChar.map_zero_eq_one]
          map_add_eq_mul' := fun a b ↦ by rw [map_add, mul_add, AddChar.map_add_eq_mul] }
      have hφx_ne : φx ≠ 1 := by
        intro h1
        have heval1 : ψ₀ ((ux : ZMod (p ^ k)) * congruenceShift p 1 k h1k 1) = 1 :=
          congrArg (fun f : AddChar (ZMod (p ^ 1)) ℂ ↦ f 1) h1
        have hcs_zero : congruenceShift p 1 k h1k 1 = 0 :=
          (Units.mul_right_eq_zero ux).mp
            ((AddChar.IsPrimitive.zmod_char_eq_one_iff (p ^ k) hψ₀ _).mp heval1)
        have h1_eq_0 : (1 : ZMod (p ^ 1)) = 0 :=
          congruenceShift_injective h1k (hcs_zero.trans (map_zero _).symm)
        have hp1_gt : 1 < p ^ 1 := by simpa only [pow_one] using hp_prime.one_lt
        have hval1 : (1 : ZMod (p ^ 1)).val = 1 := @ZMod.val_one (p ^ 1) ⟨hp1_gt⟩
        rw [h1_eq_0, ZMod.val_zero] at hval1
        exact zero_ne_one hval1
      change χ ux * ψ₀ ux * (∑ t : ZMod (p ^ 1), φx t) = 0
      rw [AddChar.sum_eq_zero_of_ne_one hφx_ne, mul_zero]
    · rw [MulChar.map_nonunit χ hx, zero_mul, zero_mul]
  rw [hrhs_zero] at hsum_t
  exact (mul_eq_zero.mp hsum_t).resolve_left (pow_ne_zero 1 (Nat.cast_ne_zero.mpr hp_prime.ne_zero))
private theorem gaussSum_one_mod_pow_one {p : ℕ} [Fact p.Prime]
    {ψ₀ : AddChar (ZMod (p ^ 1)) ℂ} (hψ₀ : ψ₀.IsPrimitive) :
    gaussSum (1 : DirichletCharacter ℂ (p ^ 1)) ψ₀ = -1 := by
  have hp_prime : p.Prime := Fact.out
  have hne1 : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp_prime.ne_zero⟩
  have hp1_gt : 1 < p ^ 1 := by simpa only [pow_one] using hp_prime.one_lt
  have hψ₀_ne : ψ₀ ≠ 1 := by
    intro h1
    have heval1 : ψ₀ 1 = 1 := congrArg (fun f : AddChar (ZMod (p ^ 1)) ℂ ↦ f 1) h1
    have h1_eq_0 : (1 : ZMod (p ^ 1)) = 0 :=
      (AddChar.IsPrimitive.zmod_char_eq_one_iff (p ^ 1) hψ₀ 1).mp heval1
    have hval1 : (1 : ZMod (p ^ 1)).val = 1 := @ZMod.val_one (p ^ 1) ⟨hp1_gt⟩
    rw [h1_eq_0, ZMod.val_zero] at hval1
    exact zero_ne_one hval1
  have hsum_ψ : (∑ x : ZMod (p ^ 1), ψ₀ x) = 0 := AddChar.sum_eq_zero_of_ne_one hψ₀_ne
  change (∑ x : ZMod (p ^ 1), (1 : DirichletCharacter ℂ (p ^ 1)) x * ψ₀ x) = -1
  have hterm : ∀ x : ZMod (p ^ 1),
      (1 : DirichletCharacter ℂ (p ^ 1)) x * ψ₀ x = ψ₀ x - if x = 0 then 1 else 0 := by
    intro x
    by_cases hx0 : x = 0
    · subst hx0
      have hnot_u : ¬ IsUnit (0 : ZMod (p ^ 1)) :=
        @not_isUnit_zero (ZMod (p ^ 1)) _ (ZMod.nontrivial_iff.mpr hp1_gt.ne')
      rw [MulChar.map_nonunit _ hnot_u, zero_mul, AddChar.map_zero_eq_one]
      simp only [↓reduceIte, sub_self]
    · simp only [hx0, ↓reduceIte, sub_zero]
      have hcop_p : Nat.Coprime x.val p := by
        refine ((Nat.Prime.coprime_iff_not_dvd hp_prime).mpr (fun hdvd ↦ hx0 ?_)).symm
        have hdvd1 : p ^ 1 ∣ x.val := by simpa only [pow_one] using hdvd
        rw [← ZMod.natCast_zmod_val x]
        exact (ZMod.natCast_eq_zero_iff x.val (p ^ 1)).mpr hdvd1
      rcases (ZMod.isUnit_iff_coprime x.val (p ^ 1)).mpr (hcop_p.pow_right 1) with ⟨u, hu⟩
      have hux : (u : ZMod (p ^ 1)) = x := by rw [hu, ZMod.natCast_zmod_val]
      rw [← hux, MulChar.one_apply_coe, one_mul]
  simp only [hterm, Finset.sum_sub_distrib, hsum_ψ, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    zero_sub]
/-- Exact characterization of Gauss-sum norm over prime powers: for every $k \ge 1$ and every
primitive additive character $\psi_0$ on $\mathbb{Z}/p^k\mathbb{Z}$, $\lvert \tau(\chi, \psi_0)
\rvert^2 = p^k$ if and only if $\chi$ is primitive modulo $p^k$. -/
theorem norm_sq_gaussSum_eq_pow_iff_isPrimitive {p k : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) {χ : DirichletCharacter ℂ (p ^ k)}
    {ψ₀ : AddChar (ZMod (p ^ k)) ℂ} (hψ₀ : ψ₀.IsPrimitive) :
    ‖gaussSum χ ψ₀‖ ^ 2 = (p : ℝ) ^ k ↔ χ.IsPrimitive := by
  refine ⟨fun hnorm ↦ ?_, fun hprim ↦ norm_sq_gaussSum_eq_pow_of_isPrimitive hprim hψ₀⟩
  by_contra hnot
  have hp_prime : p.Prime := Fact.out
  by_cases hk1 : k = 1
  · subst hk1
    have hne1 : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp_prime.ne_zero⟩
    have hcond_eq_one : χ.conductor = 1 := by
      rcases (Nat.dvd_prime_pow hp_prime).mp χ.conductor_dvd_level with ⟨j, hj_le, hj_eq⟩
      have hj_ne : j ≠ 1 := fun hj1 ↦
        hnot ((DirichletCharacter.isPrimitive_def χ).mpr (hj_eq.trans (congrArg _ hj1)))
      have hj0 : j = 0 := by omega
      rw [hj_eq, hj0, pow_zero]
    rw [DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hcond_eq_one,
      gaussSum_one_mod_pow_one hψ₀, norm_neg, norm_one, one_pow, pow_one] at hnorm
    linarith [(Nat.ofNat_le_cast (α := ℝ)).mpr hp_prime.two_le]
  · rw [gaussSum_zero_of_imprimitive_two_le (by omega) hnot hψ₀,
      norm_zero, zero_pow (by decide : 2 ≠ 0)] at hnorm
    linarith [pow_pos (Nat.cast_pos.mpr hp_prime.pos : (0 : ℝ) < p) k]
/-- For every prime $p$ and every exponent $k \ge 2$, there exists a primitive complex Dirichlet
character modulo $p^k$. -/
theorem exists_prim_dirichletChar_prime_pow (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 2 ≤ k) :
    ∃ χ : DirichletCharacter ℂ (p ^ k), χ.IsPrimitive := by
  have hp_prime : p.Prime := Fact.out
  have h1k : 1 ≤ k := by omega
  have h2k : 2 * 1 ≤ k := by omega
  let u : (ZMod (p ^ k))ˣ := congruenceUnit h1k h2k (1 : ZMod (p ^ 1))
  have hu_ne : (u : ZMod (p ^ k)) ≠ 1 := by
    intro heq
    have hshift0 : congruenceShift p 1 k h1k 1 = 0 :=
      add_eq_left.mp (heq : 1 + congruenceShift p 1 k h1k 1 = 1)
    have h1_eq_0 : (1 : ZMod (p ^ 1)) = 0 :=
      congruenceShift_injective h1k (hshift0.trans (map_zero _).symm)
    have hp1_gt : 1 < p ^ 1 := by simpa only [pow_one] using hp_prime.one_lt
    have hval1 : (1 : ZMod (p ^ 1)).val = 1 := @ZMod.val_one (p ^ 1) ⟨hp1_gt⟩
    rw [h1_eq_0, ZMod.val_zero] at hval1
    exact zero_ne_one hval1
  let e := Monoid.exponent (ZMod (p ^ k))ˣ
  have he_ne : e ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have hEnough : HasEnoughRootsOfUnity ℂ e :=
    { prim := ⟨Complex.exp (2 * Real.pi * Complex.I / e), Complex.isPrimitiveRoot_exp e he_ne⟩
      cyc := rootsOfUnity.isCyclic ℂ e }
  obtain ⟨χ, hχu⟩ :=
    @DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ _ (p ^ k)
      ⟨pow_ne_zero k hp_prime.ne_zero⟩ hEnough _ (u : ZMod (p ^ k)) hu_ne
  refine ⟨χ, ?_⟩
  rw [DirichletCharacter.isPrimitive_def]
  rcases (Nat.dvd_prime_pow hp_prime).mp χ.conductor_dvd_level with ⟨j, hj_le, hj_eq⟩
  by_cases hj_lt : j < k
  · exfalso
    have hdvd_pred : χ.conductor ∣ p ^ (k - 1) :=
      hj_eq ▸ Nat.pow_dvd_pow p (by omega : j ≤ k - 1)
    have hft : χ.FactorsThrough (p ^ (k - 1)) :=
      DirichletCharacter.FactorsThrough.mono χ χ.factorsThrough_conductor
        hdvd_pred (Nat.pow_dvd_pow p (Nat.sub_le k 1))
    have hker :=
      (DirichletCharacter.factorsThrough_iff_ker_unitsMap
        (Nat.pow_dvd_pow p (Nat.sub_le k 1))).mp hft
    have hu_ker : u ∈ (ZMod.unitsMap (Nat.pow_dvd_pow p (Nat.sub_le k 1))).ker :=
      unitsMap_congruenceUnit_eq_one h1k h2k le_rfl 1
    exact hχu (by simpa [MulChar.coe_toUnitHom] using congrArg (fun z : ℂˣ ↦ (z : ℂ)) (hker hu_ker))
  · have hjk : j = k := by omega
    rw [hj_eq, hjk]
end CongruenceGaussSums
/-! ### 2. Logarithmic Congruence Characters and Stationary-Phase Gauss-Sum Factorization -/
section StationaryPhase
/-- Logarithmic congruence additive character $\Lambda_{r, k}(\chi) \colon w \mapsto \chi(1 +
p^{k-r} w)$ on $\mathbb{Z}/p^r\mathbb{Z}$ for $2 r \le k$. -/
def logCongruenceAddChar {p r k : ℕ} (hrk : r ≤ k) (h2r : 2 * r ≤ k)
    (χ : DirichletCharacter ℂ (p ^ k)) : AddChar (ZMod (p ^ r)) ℂ where
  toFun w := χ (1 + congruenceShift p r k hrk w)
  map_zero_eq_one' := by simp
  map_add_eq_mul' w₁ w₂ := by rw [← one_add_congruenceShift_mul hrk h2r w₁ w₂, map_mul]
/-- When $\chi$ is primitive modulo $p^k$ and $1 \le r$ with $2 r \le k$, $\Lambda_{r, k}(\chi)$ is
primitive on $\mathbb{Z}/p^r\mathbb{Z}$. -/
theorem isPrimitive_logCongruenceAddChar {p r k : ℕ} [Fact p.Prime]
    (hr : 1 ≤ r) (hrk : r ≤ k) (h2r : 2 * r ≤ k)
    {χ : DirichletCharacter ℂ (p ^ k)} (hχ : χ.IsPrimitive) :
    (logCongruenceAddChar hrk h2r χ).IsPrimitive := by
  have hp_prime : p.Prime := Fact.out
  by_contra hnot
  obtain ⟨d, hd_dvd, hd_lt, hshift1⟩ :=
    @AddChar.exists_divisor_of_not_isPrimitive (p ^ r) ⟨pow_ne_zero r hp_prime.ne_zero⟩ ℂ _
      (logCongruenceAddChar hrk h2r χ) hnot
  rcases (Nat.dvd_prime_pow hp_prime).mp hd_dvd with ⟨j, hj_le, rfl⟩
  have hj_lt : j < r := by
    by_contra hj_ge
    have hjeq : j = r := le_antisymm hj_le (not_lt.mp hj_ge)
    subst hjeq
    exact lt_irrefl _ hd_lt
  have hpred_triv : ∀ z : ZMod (p ^ r),
      logCongruenceAddChar hrk h2r χ ((p ^ (r - 1) : ℕ) * z) = 1 := by
    intro z
    obtain ⟨m, hm⟩ := Nat.pow_dvd_pow p (by omega : j ≤ r - 1)
    have hcast : ((p ^ (r - 1) : ℕ) : ZMod (p ^ r)) * z =
        ((p ^ j : ℕ) : ZMod (p ^ r)) * ((m : ZMod (p ^ r)) * z) := by
      rw [hm, Nat.cast_mul, mul_assoc]
    rw [hcast, ← AddChar.mulShift_apply, hshift1, one_apply]
  have hft : χ.FactorsThrough (p ^ (k - 1)) := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (Nat.pow_dvd_pow p (Nat.sub_le k 1))]
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    have hcast_u : ((u : ZMod (p ^ k)).cast : ZMod (p ^ (k - 1))) = 1 := by
      simpa [ZMod.unitsMap_val] using
        congrArg (fun z : (ZMod (p ^ (k - 1)))ˣ ↦ (z : ZMod (p ^ (k - 1)))) hu
    have hk1_gt : 1 < p ^ (k - 1) :=
      lt_of_lt_of_le (by simpa only [pow_one] using hp_prime.one_lt)
        (Nat.pow_le_pow_right hp_prime.pos (by omega : 1 ≤ k - 1))
    have hmod_one : (u : ZMod (p ^ k)).val % p ^ (k - 1) = 1 := by
      have hvc : (((u : ZMod (p ^ k)).val : ZMod (p ^ (k - 1)))).val =
          (u : ZMod (p ^ k)).val % p ^ (k - 1) :=
        ZMod.val_natCast (p ^ (k - 1)) (u : ZMod (p ^ k)).val
      have heqc : (((u : ZMod (p ^ k)).val : ZMod (p ^ (k - 1)))) = 1 :=
        (ZMod.cast_eq_val (u : ZMod (p ^ k))).symm.trans hcast_u
      rw [heqc] at hvc
      exact hvc.symm.trans (@ZMod.val_one (p ^ (k - 1)) ⟨hk1_gt⟩)
    let q := (u : ZMod (p ^ k)).val / p ^ (k - 1)
    have hu_decomp : (u : ZMod (p ^ k)).val = 1 + p ^ (k - 1) * q := by
      have hdiv_mod := Nat.div_add_mod (u : ZMod (p ^ k)).val (p ^ (k - 1))
      rw [hmod_one] at hdiv_mod
      dsimp only [q]
      linarith
    have hu_zmod : (u : ZMod (p ^ k)) =
        1 + congruenceShift p r k hrk
          (((p ^ (r - 1) : ℕ) : ZMod (p ^ r)) * (q : ZMod (p ^ r))) := by
      rw [← ZMod.natCast_zmod_val (u : ZMod (p ^ k)), hu_decomp, Nat.cast_add, Nat.cast_one]
      congr 1
      rw [congruenceShift_apply]
      have hnat : (((p ^ (r - 1) : ℕ) : ZMod (p ^ r)) * (q : ZMod (p ^ r))) =
          (((p ^ (r - 1) * q : ℕ) : ℤ) : ZMod (p ^ r)) := by
        push_cast
        rfl
      rw [hnat, ZMod.mulCastHom_intCast]
      push_cast
      have hexp : (k - 1) = (r - 1) + (k - r) := by omega
      rw [hexp, pow_add]
      ring
    apply Units.ext
    rw [MulChar.coe_toUnitHom, Units.val_one, hu_zmod]
    exact hpred_triv (q : ZMod (p ^ r))
  have hdvd : χ.conductor ∣ p ^ (k - 1) :=
    DirichletCharacter.conductor_dvd_of_mem_conductorSet χ
      ((DirichletCharacter.mem_conductorSet_iff χ).mpr hft)
  rw [(DirichletCharacter.isPrimitive_def χ).mp hχ] at hdvd
  have hle : k ≤ k - 1 := (Nat.pow_dvd_pow_iff_le_right hp_prime.one_lt).mp hdvd
  omega
/-- Unique dual logarithmic conductor unit $c_\chi \in (\mathbb{Z}/p^r\mathbb{Z})^\times$ associated
to primitive $(\chi, \psi)$ on $\mathbb{Z}/p^k\mathbb{Z}$ for $1 \le r$ and $2 r \le k$. -/
noncomputable def dualConductorUnit {p r k : ℕ} [Fact p.Prime]
    (hr : 1 ≤ r) (hrk : r ≤ k) (h2r : 2 * r ≤ k)
    {χ : DirichletCharacter ℂ (p ^ k)} (hχ : χ.IsPrimitive)
    {ψ : AddChar (ZMod (p ^ k)) ℂ} (hψ : ψ.IsPrimitive) : (ZMod (p ^ r))ˣ := by
  classical
  have hp : p.Prime := Fact.out
  have hner : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hnek : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let ψr : AddChar (ZMod (p ^ r)) ℂ :=
    { toFun := fun w ↦ ψ (congruenceShift p r k hrk w)
      map_zero_eq_one' := by simp [AddChar.map_zero_eq_one]
      map_add_eq_mul' := fun a b ↦ by rw [map_add, AddChar.map_add_eq_mul] }
  have hprim_ψr : ψr.IsPrimitive :=
    AddChar.zmod_char_primitive_of_eq_one_only_at_zero (p ^ r) ψr fun w hw ↦
      (ZMod.mulCastHom_injective (p ^ (k - r)) (by rw [← pow_add, Nat.add_sub_of_le hrk])
        (pow_ne_zero (k - r) hp.ne_zero))
        (((AddChar.IsPrimitive.zmod_char_eq_one_iff (p ^ k) hψ _).mp hw).trans (map_zero _).symm)
  have hbij := addChar_mulShift_bijective hprim_ψr
  let b : ZMod (p ^ r) := Classical.choose (hbij.2 (logCongruenceAddChar hrk h2r χ))
  have hb_spec : ψr.mulShift b = logCongruenceAddChar hrk h2r χ :=
    Classical.choose_spec (hbij.2 (logCongruenceAddChar hrk h2r χ))
  have hb_prim : (ψr.mulShift b).IsPrimitive :=
    hb_spec ▸ isPrimitive_logCongruenceAddChar hr hrk h2r hχ
  exact (-((isPrimitive_mulShift_iff_isUnit hprim_ψr b).mp hb_prim).unit)⁻¹
private def restrictedAddChar {p r k : ℕ} (hrk : r ≤ k)
    (ψ : AddChar (ZMod (p ^ k)) ℂ) : AddChar (ZMod (p ^ r)) ℂ where
  toFun w := ψ (congruenceShift p r k hrk w)
  map_zero_eq_one' := by simp [AddChar.map_zero_eq_one]
  map_add_eq_mul' a b := by rw [map_add, AddChar.map_add_eq_mul]
private theorem isPrimitive_restrictedAddChar {p r k : ℕ} [Fact p.Prime] (hrk : r ≤ k)
    {ψ : AddChar (ZMod (p ^ k)) ℂ} (hψ : ψ.IsPrimitive) :
    (restrictedAddChar hrk ψ).IsPrimitive := by
  have hp : p.Prime := Fact.out
  have hner : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  have hnek : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  exact AddChar.zmod_char_primitive_of_eq_one_only_at_zero (p ^ r) _ fun w hw ↦
    congruenceShift_injective hrk
      (((AddChar.IsPrimitive.zmod_char_eq_one_iff (p ^ k) hψ _).mp hw).trans (map_zero _).symm)
/-- Exact logarithmic congruence expansion: for $1 \le r$ and $2 r \le k$, $\chi(1 + p^{k-r} w) =
\psi(p^{k-r} (-c_\chi^{-1} w))$ for all $w \in \mathbb{Z}/p^r\mathbb{Z}$. -/
theorem logCongruenceAddChar_eq_psi_neg_inv {p r k : ℕ} [Fact p.Prime]
    (hr : 1 ≤ r) (hrk : r ≤ k) (h2r : 2 * r ≤ k)
    {χ : DirichletCharacter ℂ (p ^ k)} (hχ : χ.IsPrimitive)
    {ψ : AddChar (ZMod (p ^ k)) ℂ} (hψ : ψ.IsPrimitive) (w : ZMod (p ^ r)) :
    χ (1 + congruenceShift p r k hrk w) = ψ (congruenceShift p r k hrk
        (-(((dualConductorUnit hr hrk h2r hχ hψ)⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * w)) := by
  classical
  have hner : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  have hprim_ψr : (restrictedAddChar hrk ψ).IsPrimitive := isPrimitive_restrictedAddChar hrk hψ
  have hbij := addChar_mulShift_bijective hprim_ψr
  let b : ZMod (p ^ r) := Classical.choose (hbij.2 (logCongruenceAddChar hrk h2r χ))
  have hb_spec : (restrictedAddChar hrk ψ).mulShift b = logCongruenceAddChar hrk h2r χ :=
    Classical.choose_spec (hbij.2 (logCongruenceAddChar hrk h2r χ))
  have hb_unit : IsUnit b :=
    (isPrimitive_mulShift_iff_isUnit hprim_ψr b).mp
      (hb_spec ▸ isPrimitive_logCongruenceAddChar hr hrk h2r hχ)
  have hc_inv :
      -(((dualConductorUnit hr hrk h2r hχ hψ)⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) = b := by
    have hu_eq : (dualConductorUnit hr hrk h2r hχ hψ)⁻¹ = -hb_unit.unit := by
      simp [dualConductorUnit, restrictedAddChar, b]
    rw [hu_eq, Units.val_neg, neg_neg, IsUnit.unit_spec]
  rw [hc_inv]
  simpa [restrictedAddChar, AddChar.mulShift_apply, logCongruenceAddChar] using
    congrArg (fun f : AddChar (ZMod (p ^ r)) ℂ ↦ f w) hb_spec.symm
private theorem stationary_phase_fiber_localization {p r k : ℕ} [Fact p.Prime]
    (hr : 1 ≤ r) (hrk : r ≤ k) (h2r : 2 * r ≤ k)
    {χ φ : DirichletCharacter ℂ (p ^ k)} (hχ : χ.IsPrimitive)
    {ψ : AddChar (ZMod (p ^ k)) ℂ} (hψ : ψ.IsPrimitive) (hagree : ∀ w : ZMod (p ^ r),
      φ (congruenceUnit hrk h2r w : ZMod (p ^ k)) = χ (congruenceUnit hrk h2r w : ZMod (p ^ k))) :
    gaussSum φ ψ = ∑ x : ZMod (p ^ k), if ZMod.castHom (Nat.pow_dvd_pow p hrk) (ZMod (p ^ r)) x =
            (((dualConductorUnit hr hrk h2r hχ hψ)⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) then
          φ x * ψ x else 0 := by
  have hp_prime : p.Prime := Fact.out
  set c := dualConductorUnit hr hrk h2r hχ hψ
  have hshift_w : ∀ w : ZMod (p ^ r),
      gaussSum φ ψ =
        ∑ x : ZMod (p ^ k), φ x * ψ x *
          (restrictedAddChar hrk ψ)
            ((-((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) +
              ZMod.castHom (Nat.pow_dvd_pow p hrk) (ZMod (p ^ r)) x) * w) := by
    intro w
    change (∑ y : ZMod (p ^ k), φ y * ψ y) = _
    rw [← Function.Bijective.sum_comp (mulRight_unit_bijective (congruenceUnit hrk h2r w))
      (fun y ↦ φ y * ψ y)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change φ (x * (congruenceUnit hrk h2r w : ZMod (p ^ k))) *
        ψ (x * (congruenceUnit hrk h2r w : ZMod (p ^ k))) = _
    rw [map_mul, hagree w]
    change φ x * χ (1 + congruenceShift p r k hrk w) *
      ψ (x * (1 + congruenceShift p r k hrk w)) = _
    have hexp_x : x * (1 + congruenceShift p r k hrk w) = x + x * congruenceShift p r k hrk w := by
      ring
    rw [hexp_x, AddChar.map_add_eq_mul, logCongruenceAddChar_eq_psi_neg_inv hr hrk h2r hχ hψ w]
    have hx_cs : x * congruenceShift p r k hrk w =
        congruenceShift p r k hrk (ZMod.castHom (Nat.pow_dvd_pow p hrk) (ZMod (p ^ r)) x * w) := by
      rw [congruenceShift_apply, congruenceShift_apply]
      have hdiv_eq : p ^ r * p ^ (k - r) = p ^ k := by rw [← pow_add, Nat.add_sub_of_le hrk]
      have hcast_eq : ZMod.castHom (Dvd.intro (p ^ (k - r)) hdiv_eq) (ZMod (p ^ r)) x =
          ZMod.castHom (Nat.pow_dvd_pow p hrk) (ZMod (p ^ r)) x := rfl
      rw [← hcast_eq, ZMod.mulCastHom_castHom_mul]
    rw [hx_cs]
    have hcomb :
        ψ (congruenceShift p r k hrk (-((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * w)) *
            ψ (congruenceShift p r k hrk
              (ZMod.castHom (Nat.pow_dvd_pow p hrk) (ZMod (p ^ r)) x * w)) =
          (restrictedAddChar hrk ψ)
            ((-((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) +
              ZMod.castHom (Nat.pow_dvd_pow p hrk) (ZMod (p ^ r)) x) * w) := by
      change ψ _ * ψ _ = ψ (congruenceShift p r k hrk _)
      rw [← AddChar.map_add_eq_mul, ← map_add, add_mul]
    calc
      φ x * ψ (congruenceShift p r k hrk (-((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * w)) *
          (ψ x * ψ (congruenceShift p r k hrk
            (ZMod.castHom (Nat.pow_dvd_pow p hrk) (ZMod (p ^ r)) x * w))) =
        φ x * ψ x *
          (ψ (congruenceShift p r k hrk (-((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * w)) *
            ψ (congruenceShift p r k hrk
              (ZMod.castHom (Nat.pow_dvd_pow p hrk) (ZMod (p ^ r)) x * w))) := by ring
      _ = _ := by rw [hcomb]
  have hsum_all : (p ^ r : ℂ) * gaussSum φ ψ =
      ∑ x : ZMod (p ^ k), φ x * ψ x *
        ∑ w : ZMod (p ^ r),
          (restrictedAddChar hrk ψ)
            (w * (-((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) +
              ZMod.castHom (Nat.pow_dvd_pow p hrk) (ZMod (p ^ r)) x)) := by
    have hlhs : (∑ _ : ZMod (p ^ r), gaussSum φ ψ) = (p ^ r : ℂ) * gaussSum φ ψ := by
      rw [Finset.sum_const, Finset.card_univ, ZMod.card (p ^ r), nsmul_eq_mul, Nat.cast_pow]
    rw [← hlhs, Finset.sum_congr rfl (fun w _ ↦ hshift_w w), Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.mul_sum]
    exact congrArg (φ x * ψ x * ·) (Finset.sum_congr rfl fun w _ ↦ congrArg _ (by ring))
  have hprim_ψr : (restrictedAddChar hrk ψ).IsPrimitive := isPrimitive_restrictedAddChar hrk hψ
  have hrhs_eval :
      (∑ x : ZMod (p ^ k), φ x * ψ x *
        ∑ w : ZMod (p ^ r),
          (restrictedAddChar hrk ψ)
            (w * (-((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) +
              ZMod.castHom (Nat.pow_dvd_pow p hrk) (ZMod (p ^ r)) x))) =
      (p ^ r : ℂ) *
        ∑ x : ZMod (p ^ k),
          if ZMod.castHom (Nat.pow_dvd_pow p hrk) (ZMod (p ^ r)) x =
              ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) then
            φ x * ψ x
          else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [AddChar.sum_mulShift _ hprim_ψr, Nat.cast_ite, Nat.cast_zero, ZMod.card (p ^ r),
      Nat.cast_pow]
    have hcond_iff :
        (-((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) +
            ZMod.castHom (Nat.pow_dvd_pow p hrk) (ZMod (p ^ r)) x = 0) ↔
          ZMod.castHom (Nat.pow_dvd_pow p hrk) (ZMod (p ^ r)) x =
            ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) :=
      ⟨fun h0 ↦ eq_of_sub_eq_zero (by rwa [sub_eq_add_neg, add_comm]),
        fun heq ↦ by rw [heq, neg_add_cancel]⟩
    by_cases hx : ZMod.castHom (Nat.pow_dvd_pow p hrk) (ZMod (p ^ r)) x =
        ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r))
    · simp only [hx, neg_add_cancel, ↓reduceIte]
      ring
    · have hne0 := mt hcond_iff.mp hx
      simp only [hne0, hx, ↓reduceIte, mul_zero]
  rw [hrhs_eval] at hsum_all
  exact mul_left_cancel₀ (pow_ne_zero r (Nat.cast_ne_zero.mpr hp_prime.ne_zero)) hsum_all
/-- Lamprecht's stationary-phase Gauss-sum stability theorem: for $1 \le r$ and $2 r \le k$, if
$\chi$ and $\psi$ are primitive on $\mathbb{Z}/p^k\mathbb{Z}$ and $\mu_0$ is any Dirichlet character
modulo $p^r$, then $\tau(\mathrm{changeLevel}(\mu_0) \cdot \chi, \psi) = \mu_0(c_\chi)^{-1}
\tau(\chi, \psi)$. -/
theorem gaussSum_mul_eq_inv_dualConductorUnit_mul {p r k : ℕ} [Fact p.Prime]
    (hr : 1 ≤ r) (hrk : r ≤ k) (h2r : 2 * r ≤ k)
    {χ : DirichletCharacter ℂ (p ^ k)} (hχ : χ.IsPrimitive)
    {ψ : AddChar (ZMod (p ^ k)) ℂ} (hψ : ψ.IsPrimitive) (μ₀ : DirichletCharacter ℂ (p ^ r)) :
    gaussSum (DirichletCharacter.changeLevel (Nat.pow_dvd_pow p hrk) μ₀ * χ) ψ =
      (μ₀ (dualConductorUnit hr hrk h2r hχ hψ))⁻¹ * gaussSum χ ψ := by
  let μ := DirichletCharacter.changeLevel (Nat.pow_dvd_pow p hrk) μ₀
  have hμ_one : ∀ w : ZMod (p ^ r), μ (congruenceUnit hrk h2r w : ZMod (p ^ k)) = 1 := by
    intro w
    have hu_map : ZMod.unitsMap (Nat.pow_dvd_pow p hrk) (congruenceUnit hrk h2r w) = 1 :=
      unitsMap_congruenceUnit_eq_one hrk h2r (by omega : r ≤ k - r) w
    change (DirichletCharacter.changeLevel (Nat.pow_dvd_pow p hrk) μ₀)
      (congruenceUnit hrk h2r w : ZMod (p ^ k)) = 1
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ (Nat.pow_dvd_pow p hrk),
      ← ZMod.unitsMap_val (Nat.pow_dvd_pow p hrk), hu_map, Units.val_one, map_one]
  rw [stationary_phase_fiber_localization hr hrk h2r (φ := μ * χ) hχ hψ
    (fun w ↦ by rw [MulChar.mul_apply, hμ_one w, one_mul]),
    stationary_phase_fiber_localization hr hrk h2r (φ := χ) hχ hψ (fun _ ↦ rfl), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  set c := dualConductorUnit hr hrk h2r hχ hψ
  by_cases hx : ZMod.castHom (Nat.pow_dvd_pow p hrk) (ZMod (p ^ r)) x =
      ((c⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r))
  · simp only [hx, ↓reduceIte, MulChar.mul_apply]
    have hx_unit : IsUnit x := by
      by_contra hnu
      have hnot_u : ¬ IsUnit (ZMod.castHom (Nat.pow_dvd_pow p hrk) (ZMod (p ^ r)) x) := by
        intro hu_r
        have hcast_x : ZMod.castHom (Nat.pow_dvd_pow p hrk) (ZMod (p ^ r)) x =
            (x.val : ZMod (p ^ r)) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val x]
          exact map_natCast _ x.val
        rw [hcast_x] at hu_r
        have hcop_r : Nat.Coprime x.val (p ^ r) := (ZMod.isUnit_iff_coprime _ _).mp hu_r
        have hdvd_p : p ∣ p ^ r := dvd_pow_self p (by omega : r ≠ 0)
        have hux : IsUnit (x.val : ZMod (p ^ k)) :=
          (ZMod.isUnit_iff_coprime x.val (p ^ k)).mpr
            ((hcop_r.coprime_dvd_right hdvd_p).pow_right k)
        rw [ZMod.natCast_zmod_val x] at hux
        exact hnu hux
      rw [hx] at hnot_u
      exact hnot_u (Units.isUnit c⁻¹)
    rcases hx_unit with ⟨ux, rfl⟩
    have hμ_eval : μ ux = (μ₀ c)⁻¹ := by
      change (DirichletCharacter.changeLevel (Nat.pow_dvd_pow p hrk) μ₀) ux = (μ₀ c)⁻¹
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ (Nat.pow_dvd_pow p hrk),
        ← ZMod.castHom_apply (h := Nat.pow_dvd_pow p hrk), hx]
      exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, map_one])
    rw [hμ_eval]
    ring
  · simp only [hx, ↓reduceIte, mul_zero]
/-- All-rank $n$-fold product factorization of twisted congruence Gauss sums: $\prod_{i=1}^n
\tau(\mu_i \chi, \psi) = (\prod_{i=1}^n \mu_{i, 0}(c_\chi))^{-1} \tau(\chi, \psi)^n$. -/
theorem prod_gaussSum_mul_eq_prod_inv_mul_pow {p r k n : ℕ} [Fact p.Prime]
    (hr : 1 ≤ r) (hrk : r ≤ k) (h2r : 2 * r ≤ k)
    {χ : DirichletCharacter ℂ (p ^ k)} (hχ : χ.IsPrimitive)
    {ψ : AddChar (ZMod (p ^ k)) ℂ} (hψ : ψ.IsPrimitive)
    (μ₀ : Fin n → DirichletCharacter ℂ (p ^ r)) : (∏ i : Fin n,
        gaussSum (DirichletCharacter.changeLevel (Nat.pow_dvd_pow p hrk) (μ₀ i) * χ) ψ) =
      (∏ i : Fin n, μ₀ i (dualConductorUnit hr hrk h2r hχ hψ))⁻¹ * (gaussSum χ ψ) ^ n := by
  simp only [gaussSum_mul_eq_inv_dualConductorUnit_mul hr hrk h2r hχ hψ, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.prod_inv_distrib]
end StationaryPhase
/-! ### 3. All-Rank Character Twists and Monomial Epsilon-Factor Stability -/
section AllRankStability
/-- Character twist $\sigma \otimes \chi = \mathrm{St}_d(\mu \chi)$. -/
noncomputable def constituentCharTwist {p : ℕ} (σ : IsobaricConstituent p)
    (χ : SmoothQuasiChar p) : IsobaricConstituent p := ⟨σ.spDimPred, σ.twistChar * χ⟩
/-- Determinant character twist $\pi \otimes \chi$. -/
noncomputable def repCharTwist {p : ℕ} (π : IsobaricRep p) (χ : SmoothQuasiChar p) :
    IsobaricRep p :=
  ⟨constituentCharTwist π.headConstituent χ,
    π.tailConstituents.map (fun σ ↦ constituentCharTwist σ χ)⟩
/-- Maximum character conductor exponent $r_{\max}(\pi) = \max_{\sigma \in \pi} a(\mu_\sigma)$
across all constituents of $\pi$. -/
noncomputable def maxCharConductorExp {p : ℕ} (π : IsobaricRep p) : ℕ :=
  (π.constituents.map fun σ ↦ σ.twistChar.conductorExp).foldr max 0
theorem conductorExp_le_maxCharExp {p : ℕ} {π : IsobaricRep p}
    {σ : IsobaricConstituent p} (hσ : σ ∈ π.constituents) :
    σ.twistChar.conductorExp ≤ maxCharConductorExp π := by
  rw [maxCharConductorExp]
  have hlist : ∀ (cs : List (IsobaricConstituent p)), σ ∈ cs →
      σ.twistChar.conductorExp ≤ (cs.map fun τ ↦ τ.twistChar.conductorExp).foldr max 0 := by
    intro cs hmem
    induction cs with
    | nil => nomatch hmem
    | cons τ rest ih =>
      rw [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp hmem with rfl | hr
      · exact le_max_left _ _
      · exact (ih hr).trans (le_max_right _ _)
  exact hlist π.constituents hσ
/-- Ramification stability threshold $B(\pi) = 2 \, r_{\max}(\pi)$ for twisted epsilon-factor
monomial stability. -/
noncomputable def stabilityThreshold {p : ℕ} (π : IsobaricRep p) : ℕ := 2 * maxCharConductorExp π
section TwistWeight
variable {p : ℕ} [Fact p.Prime]
/-- Character-twist compatibility $f((\pi \otimes \chi) \times \mathbf{1}_1) = f(\pi \times
\mathbf{1}_\chi)$. -/
theorem rankinConductor_charTwist_left (π : IsobaricRep p) (χ : SmoothQuasiChar p) :
    conductor (repCharTwist π χ) = rankinConductor π (IsobaricRep.ofChar χ) := by
  rw [conductor_eq_sum, rankinConductor_def, IsobaricRep.ofChar_constituents]
  have hconst : (repCharTwist π χ).constituents =
      π.constituents.map (fun σ ↦ constituentCharTwist σ χ) := rfl
  rw [hconst, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun σ _ ↦ ?_)
  simp only [Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    constituentPairConductor_eq_ite, IsobaricConstituent.ofChar_spDim,
    IsobaricConstituent.ofChar_twistChar, mul_one, Nat.min_eq_right σ.spDim_pos]
  rfl
/-- Character-twist compatibility $\varepsilon(s, (\pi \otimes \chi) \times \mathbf{1}_1, \psi) =
\varepsilon(s, \pi \times \mathbf{1}_\chi, \psi)$. -/
theorem rankinEpsilon_charTwist_left (s : ℂ) (π : IsobaricRep p) (χ : SmoothQuasiChar p)
    (ψ : AdditiveShiftChar p) : rankinEpsilon s (repCharTwist π χ) (IsobaricRep.ofChar 1) ψ =
      rankinEpsilon s π (IsobaricRep.ofChar χ) ψ := by
  rw [rankinEpsilon_def, rankinEpsilon_def, IsobaricRep.ofChar_constituents,
    IsobaricRep.ofChar_constituents]
  have hconst : (repCharTwist π χ).constituents =
      π.constituents.map (fun σ ↦ constituentCharTwist σ χ) := rfl
  rw [hconst, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun σ _ ↦ ?_)
  simp only [Function.comp_def, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [constituentPairEpsilon_def, constituentPairEpsilon_def]
  have hsp : (constituentCharTwist σ χ).spDim = σ.spDim := rfl
  have htw : (constituentCharTwist σ χ).twistChar = σ.twistChar * χ := rfl
  simp only [hsp, htw, IsobaricConstituent.ofChar_spDim, IsobaricConstituent.ofChar_twistChar,
    mul_one]
  have hce : (σ.twistChar * χ * 1).conductorExp = (σ.twistChar * χ).conductorExp :=
    SmoothQuasiChar.condExp_of_unitHom_eq (MonoidHom.ext fun _ ↦ by simp)
  have hcond : constituentPairConductor (constituentCharTwist σ χ) (IsobaricConstituent.ofChar 1) =
      constituentPairConductor σ (IsobaricConstituent.ofChar χ) := by
    simp only [constituentPairConductor_eq_ite, hsp, htw, IsobaricConstituent.ofChar_spDim,
      IsobaricConstituent.ofChar_twistChar, hce]
    by_cases h0 : (σ.twistChar * χ).conductorExp = 0
    · simp only [h0, ↓reduceIte]
    · simp only [h0, ↓reduceIte]
  rw [hce, hcond, SmoothQuasiChar.mul_unifVal (σ.twistChar * χ) 1, SmoothQuasiChar.one_unifVal,
    mul_one]
  by_cases h0 : (σ.twistChar * χ).conductorExp = 0
  · simp only [h0, ↓reduceIte]
  · simp only [h0, ↓reduceIte]
    congr 1
    exact tateCharEpsilon_congr s
      (MonoidHom.ext fun _ ↦ by simp [SmoothQuasiChar.mul_unitHom, SmoothQuasiChar.one_unitHom])
      (by rw [SmoothQuasiChar.mul_unifVal, SmoothQuasiChar.one_unifVal, mul_one]) ψ
/-- Lifted $p$-adic dual unit $u_{\chi, \psi} \in \mathbb{Z}_p^\times$ reducing modulo $p^{\lfloor
a(\chi)/2 \rfloor}$ to the dual conductor unit whenever $a(\chi) \ge 2$. -/
noncomputable def twistConductorPadicUnit (χ : SmoothQuasiChar p)
    (ψ : AdditiveShiftChar p) : ℤ_[p]ˣ := by
  classical
  exact
    if hm : 1 ≤ χ.conductorExp / 2 then
      Classical.choose
        (PadicInt.unitsToZModPow_surjective (p := p) (χ.conductorExp / 2)
          (dualConductorUnit hm (Nat.div_le_self _ 2) (Nat.mul_div_le _ 2)
            χ.isPrimitive_primDirichlet (ψ.isPrimitive_atLevel χ.conductorExp)))
    else 1
/-- Central-character twist weight $\omega(c_\chi) = \omega(\varpi)^{a(\chi)}
\omega_{\mathrm{unit}}(u_{\chi, \psi}) \in \mathbb{C}$ associated to $(\chi, \psi)$. -/
noncomputable def centralCharTwistWeight (ω χ : SmoothQuasiChar p) (ψ : AdditiveShiftChar p) : ℂ :=
  (ω.unifVal : ℂ) ^ χ.conductorExp * (ω.unitHom (twistConductorPadicUnit χ ψ) : ℂ)
@[scoped simp]
theorem centralCharTwistWeight_one (χ : SmoothQuasiChar p) (ψ : AdditiveShiftChar p) :
    centralCharTwistWeight 1 χ ψ = 1 := by simp [centralCharTwistWeight]
@[scoped simp]
theorem centralCharTwistWeight_mul (ω₁ ω₂ χ : SmoothQuasiChar p) (ψ : AdditiveShiftChar p) :
    centralCharTwistWeight (ω₁ * ω₂) χ ψ =
      centralCharTwistWeight ω₁ χ ψ * centralCharTwistWeight ω₂ χ ψ := by
  simp only [centralCharTwistWeight, SmoothQuasiChar.mul_unifVal, SmoothQuasiChar.mul_unitHom,
    Units.val_mul, mul_pow, MonoidHom.mul_apply]
  ring
@[scoped simp]
theorem centralCharTwistWeight_pow (ω : SmoothQuasiChar p) (d : ℕ) (χ : SmoothQuasiChar p)
    (ψ : AdditiveShiftChar p) :
    centralCharTwistWeight (ω ^ d) χ ψ = (centralCharTwistWeight ω χ ψ) ^ d := by
  rw [centralCharTwistWeight, centralCharTwistWeight, SmoothQuasiChar.pow_unifVal,
    SmoothQuasiChar.pow_unitHom, Units.val_pow_eq_pow_val, MonoidHom.pow_apply,
    Units.val_pow_eq_pow_val, mul_pow, ← pow_mul, mul_comm d χ.conductorExp, pow_mul]
/-- All-rank twisted conductor stability: whenever $a(\chi) > B(\pi)$, $f(\pi \times
\mathbf{1}_\chi) = n \, a(\chi)$. -/
theorem rankinConductor_twist_eq_rank_mul (π : IsobaricRep p) {χ : SmoothQuasiChar p}
    (hgt : stabilityThreshold π < χ.conductorExp) :
    rankinConductor π (IsobaricRep.ofChar χ) = π.rank * χ.conductorExp := by
  have hk_pos : 0 < χ.conductorExp := by omega
  have hlt_all : ∀ σ₁ ∈ π.constituents, ∀ σ₂ ∈ (IsobaricRep.ofChar χ).constituents,
      σ₁.twistChar.conductorExp < σ₂.twistChar.conductorExp := by
    intro σ₁ hσ₁ σ₂ hσ₂
    rw [IsobaricRep.ofChar_constituents, List.mem_singleton] at hσ₂
    subst hσ₂
    rw [IsobaricConstituent.ofChar_twistChar]
    have hle := conductorExp_le_maxCharExp hσ₁
    rw [stabilityThreshold] at hgt
    omega
  rw [rankinConductor_eq_mul_of_maxCharExp_lt π (IsobaricRep.ofChar χ) hlt_all]
  congr 1
  rw [conductor_eq_sum, IsobaricRep.ofChar_constituents]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    IsobaricConstituent.ofChar_twistChar, IsobaricConstituent.ofChar_spDim, hk_pos.ne',
    ↓reduceIte, one_mul]
/-- All-rank twisted analytic conductor stability above $B(\pi)$: $Q(\pi \times \mathbf{1}_\chi, t)
= p^{n \, a(\chi)} (1 + \lvert t \rvert)^n$. -/
theorem analyticConductor_twist_eq (π : IsobaricRep p) {χ : SmoothQuasiChar p}
    (hgt : stabilityThreshold π < χ.conductorExp) (t : ℝ) :
    analyticConductor π (IsobaricRep.ofChar χ) t =
      (p : ℝ) ^ (π.rank * χ.conductorExp) * (1 + |t|) ^ π.rank := by
  rw [analyticConductor_def, rankinConductor_twist_eq_rank_mul π hgt,
    IsobaricRep.rank_ofChar, mul_one]
private theorem rankinInvLFactor_twist_eq_one_of_lt (s : ℂ) (π : IsobaricRep p)
    {χ : SmoothQuasiChar p}
    (hlt : ∀ σ ∈ π.constituents, σ.twistChar.conductorExp < χ.conductorExp) :
    rankinInvLFactor s π (IsobaricRep.ofChar χ) = 1 := by
  rw [rankinInvLFactor_def, IsobaricRep.ofChar_constituents]
  have hones : π.constituents.map (fun σ₁ ↦
        ([IsobaricConstituent.ofChar χ].map fun σ₂ ↦
          constituentPairInvLFactor s σ₁ σ₂).prod) =
      π.constituents.map (fun _ ↦ (1 : ℂ)) := by
    refine List.map_congr_left fun σ hσ ↦ ?_
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [constituentPairInvLFactor_def]
    simp only [IsobaricConstituent.ofChar_twistChar, SmoothQuasiChar.condExp_mul_of_lt (hlt σ hσ)]
    have hpos : χ.conductorExp ≠ 0 := by
      have h0 := hlt σ hσ
      omega
    simp only [hpos, ↓reduceIte]
  rw [hones]
  simp
/-- Above the stability threshold $B(\pi)$, the local Rankin--Selberg Euler factor collapses
identically to $L(s, \pi \times \mathbf{1}_\chi) = 1$. -/
theorem rankinLFactor_twist_eq_one (s : ℂ) (π : IsobaricRep p) {χ : SmoothQuasiChar p}
    (hgt : stabilityThreshold π < χ.conductorExp) :
    rankinLFactor s π (IsobaricRep.ofChar χ) = 1 := by
  rw [rankinLFactor_def, rankinInvLFactor_twist_eq_one_of_lt s π]
  · exact inv_one
  · intro σ hσ
    have hle := conductorExp_le_maxCharExp hσ
    rw [stabilityThreshold] at hgt
    omega
private theorem gaussSum_prim_eq_atLevel (η : SmoothQuasiChar p) {k : ℕ}
    (hk : η.conductorExp = k) (ψ : AdditiveShiftChar p) :
    gaussSum η.primDirichlet (ψ.atLevel η.conductorExp) =
      gaussSum (η.atLevel k hk.le) (ψ.atLevel k) := by
  subst hk
  rfl
private theorem atLevel_mul_char (χ₁ χ₂ : SmoothQuasiChar p) {k : ℕ}
    (hk₁ : χ₁.conductorExp ≤ k) (hk₂ : χ₂.conductorExp ≤ k) (hk₁₂ : (χ₁ * χ₂).conductorExp ≤ k) :
    (χ₁ * χ₂).atLevel k hk₁₂ = χ₁.atLevel k hk₁ * χ₂.atLevel k hk₂ := by
  ext v
  obtain ⟨u, rfl⟩ := PadicInt.unitsToZModPow_surjective (p := p) k v
  rw [MulChar.mul_apply, SmoothQuasiChar.atLevel_unitsToZModPow,
    SmoothQuasiChar.atLevel_unitsToZModPow, SmoothQuasiChar.atLevel_unitsToZModPow,
    SmoothQuasiChar.mul_unitHom, MonoidHom.mul_apply, Units.val_mul]
private theorem tateCharEpsilon_mul_deep (s : ℂ) {μ χ : SmoothQuasiChar p}
    (hgt : 2 * μ.conductorExp < χ.conductorExp) (ψ : AdditiveShiftChar p) :
    tateCharEpsilon s (μ * χ) ψ = (centralCharTwistWeight μ χ ψ)⁻¹ * tateCharEpsilon s χ ψ := by
  have hlt : μ.conductorExp < χ.conductorExp := by omega
  have hce : (μ * χ).conductorExp = χ.conductorExp :=
    SmoothQuasiChar.condExp_mul_of_lt hlt
  have hk_ne : χ.conductorExp ≠ 0 := by omega
  have hce_ne : (μ * χ).conductorExp ≠ 0 := by omega
  rw [tateCharEpsilon_def, tateCharEpsilon_def]
  simp only [hce_ne, hk_ne, ↓reduceIte]
  set k := χ.conductorExp
  by_cases hm : 1 ≤ k / 2
  · have hm_le_k : k / 2 ≤ k := Nat.div_le_self k 2
    have h2m_le_k : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
    have hμ_le_m : μ.conductorExp ≤ k / 2 := (Nat.le_div_iff_mul_le zero_lt_two).mpr (by omega)
    let μ₀ : DirichletCharacter ℂ (p ^ (k / 2)) := μ.atLevel (k / 2) hμ_le_m
    have hgauss_eq :
        gaussSum (μ * χ).primDirichlet (ψ.atLevel (μ * χ).conductorExp) =
          (μ₀ (dualConductorUnit hm hm_le_k h2m_le_k
            χ.isPrimitive_primDirichlet (ψ.isPrimitive_atLevel k)))⁻¹ *
            gaussSum χ.primDirichlet (ψ.atLevel k) := by
      rw [gaussSum_prim_eq_atLevel (μ * χ) hce ψ, atLevel_mul_char μ χ (le_of_lt hlt) le_rfl hce.le]
      have hμ_infl : μ.atLevel k (le_of_lt hlt) =
          DirichletCharacter.changeLevel (Nat.pow_dvd_pow p hm_le_k) μ₀ := by
        ext v
        obtain ⟨u, rfl⟩ := PadicInt.unitsToZModPow_surjective (p := p) k v
        rw [SmoothQuasiChar.atLevel_unitsToZModPow,
          DirichletCharacter.changeLevel_eq_cast_of_dvd _ (Nat.pow_dvd_pow p hm_le_k),
          ← ZMod.unitsMap_val (Nat.pow_dvd_pow p hm_le_k),
          PadicInt.unitsMap_unitsToZModPow (Nat.pow_dvd_pow p hm_le_k)]
        exact (μ.atLevel_unitsToZModPow hμ_le_m u).symm
      rw [hμ_infl, ← SmoothQuasiChar.primDirichlet_def]
      exact gaussSum_mul_eq_inv_dualConductorUnit_mul hm hm_le_k h2m_le_k
        χ.isPrimitive_primDirichlet (ψ.isPrimitive_atLevel k) μ₀
    have hu_eval : (μ.unitHom (twistConductorPadicUnit χ ψ) : ℂ) =
        μ₀ (dualConductorUnit hm hm_le_k h2m_le_k
          χ.isPrimitive_primDirichlet (ψ.isPrimitive_atLevel k)) := by
      have hu_spec :
          PadicInt.unitsToZModPow (k / 2) (twistConductorPadicUnit χ ψ) =
            dualConductorUnit hm hm_le_k h2m_le_k
              χ.isPrimitive_primDirichlet (ψ.isPrimitive_atLevel k) := by
        simp only [twistConductorPadicUnit, k, hm, ↓reduceDIte]
        exact Classical.choose_spec (PadicInt.unitsToZModPow_surjective (p := p) (k / 2) _)
      rw [← μ.atLevel_unitsToZModPow hμ_le_m (twistConductorPadicUnit χ ψ), hu_spec]
    rw [hgauss_eq, hce, centralCharTwistWeight, hu_eval,
      SmoothQuasiChar.mul_unifVal, Units.val_mul, mul_inv, mul_pow, mul_inv, ← inv_pow]
    ring
  · have hμ0 : μ.conductorExp = 0 := by omega
    have hμ_triv : μ.unitHom = 1 := (SmoothQuasiChar.conductorExp_eq_zero_iff μ).mp hμ0
    have hgauss_eq :
        gaussSum (μ * χ).primDirichlet (ψ.atLevel (μ * χ).conductorExp) =
          gaussSum χ.primDirichlet (ψ.atLevel k) := by
      rw [gaussSum_prim_eq_atLevel (μ * χ) hce ψ, atLevel_mul_char μ χ (by omega) le_rfl hce.le]
      have hμk : μ.atLevel k (by omega) = 1 := by
        ext v
        obtain ⟨u, rfl⟩ := PadicInt.unitsToZModPow_surjective (p := p) k v
        rw [SmoothQuasiChar.atLevel_unitsToZModPow, hμ_triv, MonoidHom.one_apply,
          Units.val_one, MulChar.one_apply_coe]
      rw [hμk, one_mul, ← SmoothQuasiChar.primDirichlet_def]
    rw [hgauss_eq, hce, centralCharTwistWeight, hμ_triv, MonoidHom.one_apply, Units.val_one,
      mul_one, SmoothQuasiChar.mul_unifVal, Units.val_mul, mul_inv, mul_pow, ← inv_pow]
    ring
/-- All-rank twisted $\varepsilon$-factor monomial stability: for every representation $\pi$ of
arbitrary rank $n = \mathrm{rank}(\pi) \ge 1$ and every smooth quasi-character $\chi$ satisfying
$a(\chi) > B(\pi)$, $\varepsilon(s, \pi \times \mathbf{1}_\chi, \psi) = \omega_\pi(c_\chi)^{-1} \,
\varepsilon(s, \mathbf{1}_\chi, \psi)^n$. -/
theorem rankinEpsilon_twist_eq_inv_mul_pow (s : ℂ) (π : IsobaricRep p)
    {χ : SmoothQuasiChar p} (hgt : stabilityThreshold π < χ.conductorExp)
    (ψ : AdditiveShiftChar p) : rankinEpsilon s π (IsobaricRep.ofChar χ) ψ =
      (centralCharTwistWeight π.centralChar χ ψ)⁻¹ *
        (rankinEpsilon s (IsobaricRep.ofChar χ) (IsobaricRep.ofChar 1) ψ) ^ π.rank := by
  rw [rankinEpsilon_ofChar_one_right, rankinEpsilon_def, IsobaricRep.ofChar_constituents,
    IsobaricRep.centralChar_def, IsobaricRep.rank_def]
  have hconst : ∀ σ ∈ π.constituents,
      ([IsobaricConstituent.ofChar χ].map fun σ₂ ↦ constituentPairEpsilon s σ σ₂ ψ).prod =
        (centralCharTwistWeight σ.centralChar χ ψ)⁻¹ * (tateCharEpsilon s χ ψ) ^ σ.spDim := by
    intro σ hσ
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [constituentPairEpsilon_def, IsobaricConstituent.ofChar_spDim,
      IsobaricConstituent.ofChar_twistChar, mul_one]
    have hle := conductorExp_le_maxCharExp hσ
    rw [stabilityThreshold] at hgt
    have h2μ : 2 * σ.twistChar.conductorExp < χ.conductorExp := by omega
    have hce : (σ.twistChar * χ).conductorExp = χ.conductorExp :=
      SmoothQuasiChar.condExp_mul_of_lt (by omega)
    have hne : (σ.twistChar * χ).conductorExp ≠ 0 := by omega
    simp only [hne, ↓reduceIte]
    rw [tateCharEpsilon_mul_deep s h2μ ψ, mul_pow, IsobaricConstituent.centralChar_def,
      centralCharTwistWeight_pow, inv_pow]
  rw [List.map_congr_left hconst]
  clear hgt hconst
  induction π.constituents with
  | nil => simp
  | cons σ rest ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.foldr_cons,
      centralCharTwistWeight_mul, mul_inv, List.map_cons, List.sum_cons, pow_add]
    ring
/-- All-rank twisted $\gamma$-factor monomial stability: whenever $a(\chi) > B(\pi)$, $\gamma(s, \pi
\times \mathbf{1}_\chi, \psi) = \omega_\pi(c_\chi)^{-1} \, \varepsilon(s, \mathbf{1}_\chi, \psi)^n$.
-/
theorem rankinGamma_twist_eq_inv_mul_pow (s : ℂ) (π : IsobaricRep p)
    {χ : SmoothQuasiChar p} (hgt : stabilityThreshold π < χ.conductorExp)
    (ψ : AdditiveShiftChar p) : rankinGamma s π (IsobaricRep.ofChar χ) ψ =
      (centralCharTwistWeight π.centralChar χ ψ)⁻¹ *
        (rankinEpsilon s (IsobaricRep.ofChar χ) (IsobaricRep.ofChar 1) ψ) ^ π.rank := by
  rw [rankinGamma_def]
  have hP₁ : rankinInvLFactor s π (IsobaricRep.ofChar χ) = 1 := by
    refine rankinInvLFactor_twist_eq_one_of_lt s π fun σ hσ ↦ ?_
    have hle := conductorExp_le_maxCharExp hσ
    rw [stabilityThreshold] at hgt
    omega
  have hP₂ :
      rankinInvLFactor (1 - s) π.contragredient (IsobaricRep.ofChar χ).contragredient = 1 := by
    rw [IsobaricRep.contragredient_ofChar]
    refine rankinInvLFactor_twist_eq_one_of_lt (1 - s) π.contragredient fun σ hσ ↦ ?_
    rw [IsobaricRep.contragredient_constituents, List.mem_map] at hσ
    rcases hσ with ⟨τ, hτ, rfl⟩
    rw [IsobaricConstituent.dual_twistChar, SmoothQuasiChar.conductorExp_inv,
      SmoothQuasiChar.conductorExp_inv]
    have hle := conductorExp_le_maxCharExp hτ
    rw [stabilityThreshold] at hgt
    omega
  rw [hP₁, hP₂, mul_one, div_one]
  exact rankinEpsilon_twist_eq_inv_mul_pow s π hgt ψ
end TwistWeight
end AllRankStability
/-! ### 4. Explicit All-Rank Sharpness Counterexamples -/
section SharpnessCounterexamples
private theorem conductorExp_ofDirichlet_of_isPrimitive {p k : ℕ} [Fact p.Prime]
    {χ₀ : DirichletCharacter ℂ (p ^ k)} (hprim : χ₀.IsPrimitive) (α : ℂˣ) :
    (⟨k, χ₀, α⟩ : SmoothQuasiChar p).conductorExp = k := by
  have hp : p.Prime := Fact.out
  change Nat.log p χ₀.conductor = k
  rw [(DirichletCharacter.isPrimitive_def χ₀).mp hprim, Nat.log_pow hp.one_lt]
/-- Concrete rank-$\max(m, 1)$ unramified trivial principal series $1^{\boxplus m}$ ($m \ge 1$). -/
noncomputable def trivialPrincipalRep (p m : ℕ) : IsobaricRep p :=
  ⟨IsobaricConstituent.ofChar 1, List.replicate (m - 1) (IsobaricConstituent.ofChar 1)⟩
/-- Concrete twisted Steinberg representation $\mathrm{St}_n(\mu)$ (rank $n$ for $n \ge 1$). -/
def steinbergTwisted {p : ℕ} (n : ℕ) (μ : SmoothQuasiChar p) : IsobaricRep p :=
  IsobaricRep.ofConstituent ⟨n - 1, μ⟩
@[scoped simp] theorem rank_steinbergTwisted {p n : ℕ} (hn : 0 < n) (μ : SmoothQuasiChar p) :
    (steinbergTwisted n μ).rank = n := by
  rw [steinbergTwisted, IsobaricRep.rank_ofConstituent]
  exact Nat.sub_add_cancel hn
/-- For every rank $n \ge 1$ and ramified $\mu$ ($a(\mu) \ge 1$), $\mathrm{St}_n(\mu)$ has conductor
$f(\mathrm{St}_n(\mu)) = n \, a(\mu) \ge n$. -/
theorem conductor_steinbergTwisted_ge_rank {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    {μ : SmoothQuasiChar p} (hμ : 0 < μ.conductorExp) : n ≤ conductor (steinbergTwisted n μ) := by
  rw [conductor_eq_sum, steinbergTwisted, IsobaricRep.ofConstituent_constituents]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, hμ.ne', ↓reduceIte]
  rw [show (⟨n - 1, μ⟩ : IsobaricConstituent p).spDim = n from Nat.sub_add_cancel hn]
  exact Nat.le_mul_of_pos_right n hμ
private theorem trivialPrincipalRep_constituents {p m : ℕ} (hm : 0 < m) :
    (trivialPrincipalRep p m).constituents = List.replicate m (IsobaricConstituent.ofChar 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero hm.ne' with ⟨d, rfl⟩
  rfl
private theorem rank_trivialPrincipalRep {p m : ℕ} (hm : 0 < m) :
    (trivialPrincipalRep p m).rank = m := by
  rw [IsobaricRep.rank_def, trivialPrincipalRep_constituents hm]
  simp [IsobaricConstituent.ofChar_spDim]
private theorem isUnramified_trivialPrincipalRep {p m : ℕ} [Fact p.Prime] (hm : 0 < m) :
    (trivialPrincipalRep p m).IsUnramified := by
  intro σ hσ
  rw [trivialPrincipalRep_constituents hm] at hσ
  rcases List.eq_of_mem_replicate hσ with rfl
  exact ⟨rfl, SmoothQuasiChar.conductorExp_one⟩
/-- Canonical unitary smooth quasi-character of conductor exponent $2$ at any prime $p$. -/
noncomputable def primSmoothCharModSq (p : ℕ) [Fact p.Prime] : SmoothQuasiChar p := by
  classical
  exact ⟨2,
    Classical.choose (exists_prim_dirichletChar_prime_pow p (k := 2) (by decide)), 1⟩
@[scoped simp] theorem conductorExp_primSmoothCharModSq (p : ℕ) [Fact p.Prime] :
    (primSmoothCharModSq p).conductorExp = 2 := by
  classical
  exact conductorExp_ofDirichlet_of_isPrimitive
    (Classical.choose_spec (exists_prim_dirichletChar_prime_pow p (k := 2) (by decide))) 1
private theorem isUnitary_primSmoothCharModSq (p : ℕ) [Fact p.Prime] :
    (primSmoothCharModSq p).IsUnitary := norm_one
/-- Concrete rank-$n$ ($n \ge 2$) ramified representation $\pi = \mu_{\mathrm{sq}}^{-1} \boxplus
1^{\boxplus (n - 1)}$ exhibiting constituent conductor cancellation below the stability threshold.
-/
noncomputable def cancellingRankNRep (p : ℕ) [Fact p.Prime] (n : ℕ) : IsobaricRep p :=
  (IsobaricRep.ofChar (primSmoothCharModSq p)⁻¹).isobaricSum (trivialPrincipalRep p (n - 1))
@[scoped simp] theorem rank_cancellingRankNRep {p n : ℕ} [Fact p.Prime] (hn : 2 ≤ n) :
    (cancellingRankNRep p n).rank = n := by
  rw [cancellingRankNRep, IsobaricRep.rank_isobaricSum, IsobaricRep.rank_ofChar,
    rank_trivialPrincipalRep (by omega)]
  omega
/-- Closed rank-$2$ ramified cancelling representation at $p = 3$. -/
noncomputable def cancellingRankTwoThree : IsobaricRep 3 :=
  @cancellingRankNRep 3 ⟨Nat.prime_three⟩ 2
/-- Closed rank-$3$ ramified cancelling representation at $p = 5$. -/
noncomputable def cancellingRankThreeFive : IsobaricRep 5 := @cancellingRankNRep 5 ⟨by decide⟩ 3
/-- Exact rank $\mathrm{rank}(\pi_{\mathrm{canc}}(3, 2)) = 2$ of `cancellingRankTwoThree`. -/
@[scoped simp] theorem rank_cancellingRankTwoThree : cancellingRankTwoThree.rank = 2 :=
  @rank_cancellingRankNRep 3 2 ⟨Nat.prime_three⟩ (by decide)
/-- Exact rank $\mathrm{rank}(\pi_{\mathrm{canc}}(5, 3)) = 3$ of `cancellingRankThreeFive`. -/
@[scoped simp] theorem rank_cancellingRankThreeFive : cancellingRankThreeFive.rank = 3 :=
  @rank_cancellingRankNRep 5 3 ⟨by decide⟩ (by decide)
/-- Sharpness I: below the stability threshold $B(\pi)$, twisting `cancellingRankNRep` of rank $n
\ge 2$ by $\chi = \mu_{\mathrm{sq}}$ strictly drops the conductor to $f(\pi \times \mathbf{1}_\chi)
= (n - 1) a(\chi) < n \, a(\chi)$. -/
theorem rankinConductor_cancellingRankNRep_lt (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) :
    rankinConductor (cancellingRankNRep p n) (IsobaricRep.ofChar (primSmoothCharModSq p)) =
      (n - 1) * (primSmoothCharModSq p).conductorExp ∧
    rankinConductor (cancellingRankNRep p n) (IsobaricRep.ofChar (primSmoothCharModSq p)) <
      (cancellingRankNRep p n).rank * (primSmoothCharModSq p).conductorExp := by
  set χ := primSmoothCharModSq p
  have hpos : 0 < χ.conductorExp := by simp [χ]
  have hfirst : rankinConductor (IsobaricRep.ofChar χ⁻¹) (IsobaricRep.ofChar χ) = 0 := by
    simp only [rankinConductor_def, IsobaricRep.ofChar_constituents, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, constituentPairConductor_eq_ite,
      IsobaricConstituent.ofChar_spDim, IsobaricConstituent.ofChar_twistChar,
      SmoothQuasiChar.conductorExp_inv_mul_self, ↓reduceIte, min_self, Nat.sub_self]
  have hrest : rankinConductor (trivialPrincipalRep p (n - 1))
        (IsobaricRep.ofChar χ) = (n - 1) * χ.conductorExp := by
    rw [rankinConductor_of_isUnramified_left (isUnramified_trivialPrincipalRep (by omega)),
      rank_trivialPrincipalRep (by omega), conductor_eq_sum, IsobaricRep.ofChar_constituents]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      IsobaricConstituent.ofChar_twistChar, IsobaricConstituent.ofChar_spDim, hpos.ne',
      ↓reduceIte, one_mul]
  have htot : rankinConductor (cancellingRankNRep p n) (IsobaricRep.ofChar χ) =
      (n - 1) * χ.conductorExp := by
    rw [cancellingRankNRep, rankinConductor_isobaricSum_left, hfirst, hrest, zero_add]
  refine ⟨htot, ?_⟩
  rw [htot, rank_cancellingRankNRep hn]
  exact (Nat.mul_lt_mul_right hpos).mpr (by omega)
/-- Existential sharpness witness for sub-threshold conductor drop across every prime $p$ and every
rank $n \ge 2$. -/
theorem exists_ramified_rank_ge_two_conductor_drop (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) :
    ∃ (π : IsobaricRep p) (χ : SmoothQuasiChar p),
      π.rank = n ∧ 0 < conductor π ∧ χ.conductorExp ≤ stabilityThreshold π ∧
      rankinConductor π (IsobaricRep.ofChar χ) < π.rank * χ.conductorExp := by
  let χ := primSmoothCharModSq p
  refine ⟨cancellingRankNRep p n, χ, rank_cancellingRankNRep hn, ?_, ?_,
    (rankinConductor_cancellingRankNRep_lt p hn).2⟩
  · rw [cancellingRankNRep, conductor_isobaricSum, conductor_eq_sum,
      IsobaricRep.ofChar_constituents]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      IsobaricConstituent.ofChar_twistChar, IsobaricConstituent.ofChar_spDim,
      SmoothQuasiChar.conductorExp_inv, conductorExp_primSmoothCharModSq, OfNat.ofNat_ne_zero,
      ↓reduceIte, one_mul]
    omega
  · have hmem : IsobaricConstituent.ofChar χ⁻¹ ∈ (cancellingRankNRep p n).constituents := by
      simp only [cancellingRankNRep, IsobaricRep.isobaricSum_constituents, List.mem_append,
        IsobaricRep.ofChar_constituents, List.mem_singleton]
      exact Or.inl rfl
    have hle := conductorExp_le_maxCharExp hmem
    rw [IsobaricConstituent.ofChar_twistChar, SmoothQuasiChar.conductorExp_inv] at hle
    rw [stabilityThreshold]
    omega
/-- Sharpness II(a): for any $a(\chi) > B(\pi)$, if $\omega_\pi(c_\chi) \neq 1$, then the naive
unweighted formula $\varepsilon(s, \pi \times \mathbf{1}_\chi, \psi) = \varepsilon(s,
\mathbf{1}_\chi, \psi)^n$ fails at every $s \in \mathbb{C}$. -/
theorem rankinEpsilon_twist_ne_of_wt_ne_one {p : ℕ} [Fact p.Prime] (s : ℂ)
    (π : IsobaricRep p) {χ : SmoothQuasiChar p}
    (hgt : stabilityThreshold π < χ.conductorExp) (ψ : AdditiveShiftChar p)
    (hw : centralCharTwistWeight π.centralChar χ ψ ≠ 1) :
    rankinEpsilon s π (IsobaricRep.ofChar χ) ψ ≠
      (rankinEpsilon s (IsobaricRep.ofChar χ) (IsobaricRep.ofChar 1) ψ) ^ π.rank := by
  rw [rankinEpsilon_twist_eq_inv_mul_pow s π hgt ψ]
  have hk_ne : χ.conductorExp ≠ 0 := by omega
  have heps_ne : rankinEpsilon s (IsobaricRep.ofChar χ) (IsobaricRep.ofChar 1) ψ ≠ 0 := by
    rw [rankinEpsilon_ofChar_one_right, tateCharEpsilon_def]
    simp only [hk_ne, ↓reduceIte]
    have h1 : ((χ.unifVal : ℂ))⁻¹ ^ χ.conductorExp ≠ 0 :=
      pow_ne_zero _ (inv_ne_zero (Units.ne_zero χ.unifVal))
    have h2 : gaussSum χ.primDirichlet (ψ.atLevel χ.conductorExp) ≠ 0 :=
      DirichletCharacter.gaussSum_ne_zero_of_isPrimitive
        χ.isPrimitive_primDirichlet (ψ.isPrimitive_atLevel χ.conductorExp)
    have h3 : (p : ℂ) ^ (-(χ.conductorExp : ℂ) * s) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)]
      exact Complex.exp_ne_zero _
    exact mul_ne_zero (mul_ne_zero h1 h2) h3
  intro heq
  have hinv_eq_one : (centralCharTwistWeight π.centralChar χ ψ)⁻¹ = 1 :=
    mul_right_cancel₀ (pow_ne_zero _ heps_ne) (heq.trans (one_mul _).symm)
  exact hw (inv_eq_one.mp hinv_eq_one)
private theorem dualConductorUnit_mulShift {p r k : ℕ} [Fact p.Prime]
    (hr : 1 ≤ r) (hrk : r ≤ k) (h2r : 2 * r ≤ k)
    {χ : DirichletCharacter ℂ (p ^ k)} (hχ : χ.IsPrimitive)
    {ψ : AddChar (ZMod (p ^ k)) ℂ} (hψ : ψ.IsPrimitive) (g : (ZMod (p ^ k))ˣ) :
    dualConductorUnit hr hrk h2r hχ
        ((@isPrimitive_mulShift_iff_isUnit (p ^ k) ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩ ψ
          hψ (g : ZMod (p ^ k))).mpr (Units.isUnit g)) =
      ZMod.unitsMap (Nat.pow_dvd_pow p hrk) g * dualConductorUnit hr hrk h2r hχ hψ := by
  have hnek : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  have hner : NeZero (p ^ r) := ⟨pow_ne_zero r (Fact.out : p.Prime).ne_zero⟩
  have hψg : (ψ.mulShift (g : ZMod (p ^ k))).IsPrimitive :=
    (isPrimitive_mulShift_iff_isUnit hψ (g : ZMod (p ^ k))).mpr (Units.isUnit g)
  set c₁ := dualConductorUnit hr hrk h2r hχ hψg
  set c₀ := dualConductorUnit hr hrk h2r hχ hψ
  set gr := ZMod.unitsMap (Nat.pow_dvd_pow p hrk) g
  have hprim_ψr : (restrictedAddChar hrk ψ).IsPrimitive := isPrimitive_restrictedAddChar hrk hψ
  have heq_char :
      (restrictedAddChar hrk ψ).mulShift (-((gr * c₁⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r))) =
        (restrictedAddChar hrk ψ).mulShift (-((c₀⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r))) := by
    ext w
    rw [AddChar.mulShift_apply, AddChar.mulShift_apply]
    change ψ (congruenceShift p r k hrk (-((gr * c₁⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * w)) =
      ψ (congruenceShift p r k hrk (-((c₀⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * w))
    rw [← logCongruenceAddChar_eq_psi_neg_inv hr hrk h2r hχ hψ w,
      logCongruenceAddChar_eq_psi_neg_inv hr hrk h2r hχ hψg w, AddChar.mulShift_apply]
    congr 1
    rw [congruenceShift_apply, congruenceShift_apply]
    have hdiv_eq : p ^ r * p ^ (k - r) = p ^ k := by rw [← pow_add, Nat.add_sub_of_le hrk]
    have hg_cast : ((gr : ZMod (p ^ r))) =
        ZMod.castHom (Dvd.intro (p ^ (k - r)) hdiv_eq) (ZMod (p ^ r)) (g : ZMod (p ^ k)) := by
      rw [ZMod.castHom_apply]
      exact ZMod.unitsMap_val (Nat.pow_dvd_pow p hrk) g
    have harg : -((gr * c₁⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * w =
        ZMod.castHom (Dvd.intro (p ^ (k - r)) hdiv_eq) (ZMod (p ^ r)) (g : ZMod (p ^ k)) *
          (-((c₁⁻¹ : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * w) := by
      rw [Units.val_mul, ← hg_cast]
      ring
    rw [harg, ZMod.mulCastHom_castHom_mul]
  have hu_eq : gr * c₁⁻¹ = c₀⁻¹ :=
    Units.ext (neg_inj.mp (AddChar.to_mulShift_inj_of_isPrimitive hprim_ψr heq_char))
  calc
    c₁ = (c₁⁻¹)⁻¹ := (inv_inv c₁).symm
    _ = (gr⁻¹ * c₀⁻¹)⁻¹ := by rw [eq_inv_mul_of_mul_eq hu_eq]
    _ = gr * c₀ := by rw [mul_inv_rev, inv_inv, inv_inv, mul_comm]
private theorem centralCharTwistWeight_unitShift {p : ℕ} [Fact p.Prime]
    {μ χ : SmoothQuasiChar p} (hm : 1 ≤ χ.conductorExp / 2)
    (hμ_le : μ.conductorExp ≤ χ.conductorExp / 2) (ψ₀ : AdditiveShiftChar p) (g : ℤ_[p]ˣ) :
    centralCharTwistWeight μ χ (ψ₀.unitShift g) =
      (μ.unitHom g : ℂ) * centralCharTwistWeight μ χ ψ₀ := by
  let ψ₁ := ψ₀.unitShift g
  have hu0_spec :
      PadicInt.unitsToZModPow (χ.conductorExp / 2) (twistConductorPadicUnit χ ψ₀) =
        dualConductorUnit hm (Nat.div_le_self _ 2) (Nat.mul_div_le _ 2)
          χ.isPrimitive_primDirichlet (ψ₀.isPrimitive_atLevel χ.conductorExp) := by
    simp only [twistConductorPadicUnit, hm, ↓reduceDIte]
    exact Classical.choose_spec (PadicInt.unitsToZModPow_surjective _ _)
  have hu1_spec :
      PadicInt.unitsToZModPow (χ.conductorExp / 2) (twistConductorPadicUnit χ ψ₁) =
        dualConductorUnit hm (Nat.div_le_self _ 2) (Nat.mul_div_le _ 2)
          χ.isPrimitive_primDirichlet (ψ₁.isPrimitive_atLevel χ.conductorExp) := by
    simp only [twistConductorPadicUnit, hm, ↓reduceDIte]
    exact Classical.choose_spec (PadicInt.unitsToZModPow_surjective _ _)
  have hψ1_eq : ψ₁.atLevel χ.conductorExp =
      (ψ₀.atLevel χ.conductorExp).mulShift (PadicInt.unitsToZModPow χ.conductorExp g) :=
    AdditiveShiftChar.atLevel_unitShift ψ₀ g χ.conductorExp
  have hdual_rel :
      PadicInt.unitsToZModPow (χ.conductorExp / 2) (twistConductorPadicUnit χ ψ₁) =
        PadicInt.unitsToZModPow (χ.conductorExp / 2) g *
          PadicInt.unitsToZModPow (χ.conductorExp / 2) (twistConductorPadicUnit χ ψ₀) := by
    rw [hu1_spec, hu0_spec]
    have hcast_dual :
        ∀ (ψ' : AddChar (ZMod (p ^ χ.conductorExp)) ℂ) (hψ' : ψ'.IsPrimitive)
          (heq : ψ' = (ψ₀.atLevel χ.conductorExp).mulShift
            (PadicInt.unitsToZModPow χ.conductorExp g)),
          dualConductorUnit hm (Nat.div_le_self _ 2) (Nat.mul_div_le _ 2)
              χ.isPrimitive_primDirichlet hψ' =
            ZMod.unitsMap (Nat.pow_dvd_pow p (Nat.div_le_self _ 2))
              (PadicInt.unitsToZModPow χ.conductorExp g) *
              dualConductorUnit hm (Nat.div_le_self _ 2) (Nat.mul_div_le _ 2)
                χ.isPrimitive_primDirichlet (ψ₀.isPrimitive_atLevel χ.conductorExp) := by
      intro ψ' hψ' heq
      subst heq
      exact dualConductorUnit_mulShift hm (Nat.div_le_self _ 2) (Nat.mul_div_le _ 2)
        χ.isPrimitive_primDirichlet (ψ₀.isPrimitive_atLevel χ.conductorExp)
        (PadicInt.unitsToZModPow χ.conductorExp g)
    rw [hcast_dual (ψ₁.atLevel χ.conductorExp) (ψ₁.isPrimitive_atLevel χ.conductorExp) hψ1_eq,
      PadicInt.unitsMap_unitsToZModPow]
  have hval_rel : (μ.unitHom (twistConductorPadicUnit χ ψ₁) : ℂ) =
      (μ.unitHom g : ℂ) * (μ.unitHom (twistConductorPadicUnit χ ψ₀) : ℂ) := by
    rw [← μ.atLevel_unitsToZModPow hμ_le (twistConductorPadicUnit χ ψ₁),
      ← μ.atLevel_unitsToZModPow hμ_le g,
      ← μ.atLevel_unitsToZModPow hμ_le (twistConductorPadicUnit χ ψ₀),
      hdual_rel, Units.val_mul, map_mul]
  rw [centralCharTwistWeight, centralCharTwistWeight, hval_rel]
  ring
private theorem centralCharTwistWeight_foldr {p : ℕ} [Fact p.Prime]
    (xs : List (SmoothQuasiChar p)) (χ : SmoothQuasiChar p) (ψ : AdditiveShiftChar p) :
    centralCharTwistWeight (xs.foldr (· * ·) 1) χ ψ =
      (xs.map fun ω ↦ centralCharTwistWeight ω χ ψ).prod := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp [ih]
private theorem foldr_max_replicate_zero : ∀ d : ℕ, (List.replicate d 0).foldr max 0 = 0
  | 0 => rfl
  | d + 1 => by simp [List.replicate_succ, foldr_max_replicate_zero d]
/-- Sharpness II(b): for every prime $p$ and every rank $n \ge 2$, there exist a unitary ramified
representation $\pi$ of rank $n$, a deep character $\chi$ with $a(\chi) > B(\pi)$, and an additive
character $\psi$ such that $\omega_\pi(c_\chi) \neq 1$, forcing $\varepsilon(s, \pi \times
\mathbf{1}_\chi, \psi) \neq \varepsilon(s, \mathbf{1}_\chi, \psi)^n$ for all $s \in \mathbb{C}$. -/
theorem exists_deep_twist_weight_ne_one (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) :
    ∃ (π : IsobaricRep p) (χ : SmoothQuasiChar p) (ψ : AdditiveShiftChar p),
      π.rank = n ∧ π.IsUnitary ∧ stabilityThreshold π < χ.conductorExp ∧
      centralCharTwistWeight π.centralChar χ ψ ≠ 1 := by
  let μ := primSmoothCharModSq p
  let π : IsobaricRep p := (IsobaricRep.ofChar μ).isobaricSum (trivialPrincipalRep p (n - 1))
  have hn1 : 0 < n - 1 := by omega
  have hrank : π.rank = n := by
    simp only [π, IsobaricRep.rank_isobaricSum, IsobaricRep.rank_ofChar,
      rank_trivialPrincipalRep hn1]
    omega
  have hunit : π.IsUnitary := by
    intro σ hσ
    simp only [π, IsobaricRep.isobaricSum_constituents, List.mem_append,
      IsobaricRep.ofChar_constituents, List.mem_singleton,
      trivialPrincipalRep_constituents hn1] at hσ
    rcases hσ with rfl | hrep
    · exact isUnitary_primSmoothCharModSq p
    · rcases List.eq_of_mem_replicate hrep with rfl
      rw [IsobaricConstituent.ofChar_twistChar, SmoothQuasiChar.isUnitary_iff]
      simp
  have hweight_eq : ∀ (χ : SmoothQuasiChar p) (ψ : AdditiveShiftChar p),
      centralCharTwistWeight π.centralChar χ ψ = centralCharTwistWeight μ χ ψ := by
    intro χ ψ
    rw [IsobaricRep.centralChar_def, centralCharTwistWeight_foldr]
    simp [π, trivialPrincipalRep_constituents hn1, IsobaricConstituent.centralChar_def]
  have hthresh_eq : stabilityThreshold π = 4 := by
    have hmax_eq : maxCharConductorExp π = 2 := by
      simp only [maxCharConductorExp, π, IsobaricRep.isobaricSum_constituents,
        IsobaricRep.ofChar_constituents, trivialPrincipalRep_constituents hn1,
        List.cons_append, List.nil_append, List.map_cons, List.foldr_cons,
        IsobaricConstituent.ofChar_twistChar, List.map_replicate, SmoothQuasiChar.conductorExp_one,
        foldr_max_replicate_zero, μ, conductorExp_primSmoothCharModSq]
      rfl
    rw [stabilityThreshold, hmax_eq]
  obtain ⟨χ₀, hχ₀⟩ := exists_prim_dirichletChar_prime_pow p (k := 6) (by decide)
  let χ : SmoothQuasiChar p := ⟨6, χ₀, 1⟩
  have hχ_exp : χ.conductorExp = 6 := conductorExp_ofDirichlet_of_isPrimitive hχ₀ 1
  have hgt : stabilityThreshold π < χ.conductorExp := by omega
  let ψ₀ := AdditiveShiftChar.std p
  by_cases hw0 : centralCharTwistWeight μ χ ψ₀ = 1
  · have hμ_ne : μ.unitHom ≠ 1 := by
      intro h1
      have h0 : μ.conductorExp = 0 := (SmoothQuasiChar.conductorExp_eq_zero_iff μ).mpr h1
      simp [μ] at h0
    obtain ⟨g, hg⟩ := DFunLike.ne_iff.mp hμ_ne
    have hg_val : (μ.unitHom g : ℂ) ≠ 1 := fun hc ↦ hg (Units.ext hc)
    let ψ₁ := ψ₀.unitShift g
    have hμ_le : μ.conductorExp ≤ χ.conductorExp / 2 := by simp [μ, hχ_exp]
    have hw_shift : centralCharTwistWeight μ χ ψ₁ ≠ 1 := by
      rw [centralCharTwistWeight_unitShift (by omega) hμ_le ψ₀ g, hw0, mul_one]
      exact hg_val
    refine ⟨π, χ, ψ₁, hrank, hunit, hgt, ?_⟩
    rwa [hweight_eq]
  · refine ⟨π, χ, ψ₀, hrank, hunit, hgt, ?_⟩
    rwa [hweight_eq]
/-- Existential failure of unweighted monomial epsilon stability across all ranks $n \ge 2$. -/
theorem exists_deep_twist_epsilon_ne_pow (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 2 ≤ n) (s : ℂ) :
    ∃ (π : IsobaricRep p) (χ : SmoothQuasiChar p) (ψ : AdditiveShiftChar p),
      π.rank = n ∧ π.IsUnitary ∧ stabilityThreshold π < χ.conductorExp ∧
      rankinEpsilon s π (IsobaricRep.ofChar χ) ψ ≠
        (rankinEpsilon s (IsobaricRep.ofChar χ) (IsobaricRep.ofChar 1) ψ) ^ π.rank := by
  obtain ⟨π, χ, ψ, hr, hu, hgt, hw⟩ := exists_deep_twist_weight_ne_one p hn
  exact ⟨π, χ, ψ, hr, hu, hgt, rankinEpsilon_twist_ne_of_wt_ne_one s π hgt ψ hw⟩
/-- Concrete imprimitive Dirichlet character modulo $p^2$ given by the trivial character at level
$p^2$. -/
noncomputable def imprimitiveModPrimeSq (p : ℕ) : DirichletCharacter ℂ (p ^ 2) := 1
/-- Sharpness III(a): `imprimitiveModPrimeSq p` is imprimitive modulo $p^2$. -/
theorem not_isPrimitive_imprimitiveModPrimeSq (p : ℕ) [Fact p.Prime] :
    ¬ (imprimitiveModPrimeSq p).IsPrimitive := by
  have hp_prime : p.Prime := Fact.out
  have hne : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp_prime.ne_zero⟩
  rw [imprimitiveModPrimeSq, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one]
  have hp2 : 1 < p ^ 2 := by nlinarith [hp_prime.two_le]
  omega
/-- Sharpness III(b): the Gauss sum of `imprimitiveModPrimeSq p` against any primitive additive
character on $\mathbb{Z}/p^2\mathbb{Z}$ vanishes identically. -/
theorem gaussSum_imprimitiveModPrimeSq_eq_zero (p : ℕ) [Fact p.Prime]
    {ψ : AddChar (ZMod (p ^ 2)) ℂ} (hψ : ψ.IsPrimitive) :
    gaussSum (imprimitiveModPrimeSq p) ψ = 0 :=
  gaussSum_zero_of_imprimitive_two_le (by decide)
    (not_isPrimitive_imprimitiveModPrimeSq p) hψ
/-- Sharpness III(c): the primitive Gauss-sum norm identity $\lvert \tau(\chi, \psi) \rvert^2 = p^2$
fails for `imprimitiveModPrimeSq p`. -/
theorem norm_sq_gaussSum_imprimModSq_ne_pow (p : ℕ) [Fact p.Prime]
    {ψ : AddChar (ZMod (p ^ 2)) ℂ} (hψ : ψ.IsPrimitive) :
    ‖gaussSum (imprimitiveModPrimeSq p) ψ‖ ^ 2 ≠ (p : ℝ) ^ 2 := by
  intro heq
  exact not_isPrimitive_imprimitiveModPrimeSq p
    ((norm_sq_gaussSum_eq_pow_iff_isPrimitive (by decide : 1 ≤ 2) hψ).mp heq)
/-- Sharpness III(d): at level $p$, the trivial Dirichlet character modulo $p$ fails the primitive
Gauss-sum norm identity $\lvert \tau(\mathbf{1}_p, \psi) \rvert^2 = p$. -/
theorem norm_sq_gaussSum_trivial_mod_prime_ne (p : ℕ) [Fact p.Prime]
    {ψ : AddChar (ZMod (p ^ 1)) ℂ} (hψ : ψ.IsPrimitive) :
    ‖gaussSum (1 : DirichletCharacter ℂ (p ^ 1)) ψ‖ ^ 2 ≠ (p : ℝ) ^ 1 := by
  intro heq
  have hp_prime : p.Prime := Fact.out
  have hne : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp_prime.ne_zero⟩
  have hprim := (norm_sq_gaussSum_eq_pow_iff_isPrimitive le_rfl hψ).mp heq
  rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one, pow_one] at hprim
  exact absurd hprim hp_prime.one_lt.ne
end SharpnessCounterexamples
end RepresentationTheory.PadicGroups.DeepTwistMonomial
