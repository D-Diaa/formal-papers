module

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import PaperLib.Algebra.Virasoro.Basic

/-!
# The Neveu–Schwarz Super-Virasoro Algebra

Constructs the Neveu–Schwarz (antiperiodic) super-Virasoro carrier
`LieAlgebra.Virasoro.NeveuSchwarz` over any commutative ring `K`, its canonical `ZMod 2`-grading,
and its three-parameter family of superbrackets `deformedNSBracket K αL κL κC` over any
`ℚ`-algebra `K`, proving the sharp graded Jacobi criterion `κC = 2 * αL * κL`, the canonical
Friedan–Martinec–Shenker `LieSuperalgebra` instance, and closure of the 5-dimensional centerless
`osp(1|2)` graded subalgebra.

## Main declarations

* `LieAlgebra.Virasoro.NeveuSchwarz`, `nsL`, `nsG`, `nsC`, `neveuSchwarzGrading`,
  `instDecompositionNeveuSchwarzGrading`, `linearMap_ext_ns`: Neveu–Schwarz superspace carrier,
  generators, `ZMod 2`-grading, and linear-map extensionality.
* `LieAlgebra.Virasoro.halfIntVal`, `nsLGWeight`, `nsGModeCocycle`, `deformedNSBracket`,
  `deformedNSBracket_mem_grading`, `deformedNSBracket_skew`,
  `deformedNSBracket_jacobi_nsL_nsG_nsG`, `deformedNSBracket_jacobi_iff`,
  `lieSuperalgebraOfJacobi`, `instLieSuperalgebraNeveuSchwarz`, `osp12Submodule`,
  `deformedNSBracket_mem_osp12Submodule`: three-parameter superbracket, sharp graded Jacobi
  theorem (`κC = 2 * αL * κL`), canonical Lie superalgebra instance, and `osp(1|2)` subalgebra.
-/

@[expose] public section

namespace LieAlgebra.Virasoro

/-! ### 1. Neveu–Schwarz Carrier, Generators, and `ZMod 2`-Grading -/

/-- The Neveu–Schwarz super-Virasoro carrier over a commutative ring `K`, realized as finitely
supported bosonic modes `evenMode` (`L_m`, `m ∈ ℤ`), finitely supported fermionic modes `oddMode`
(`G_{k + 1/2}`, `k ∈ ℤ`), and central scalar `central` (`C`). -/
@[ext]
structure NeveuSchwarz (K : Type*) [CommRing K] where
  /-- Coefficient function on the even Virasoro modes `L_m` (`m ∈ ℤ`). -/
  evenMode : ℤ →₀ K
  /-- Coefficient function on the half-integer odd modes `G_{k + 1/2}` (`k ∈ ℤ`). -/
  oddMode : ℤ →₀ K
  /-- Coefficient of the central generator `C`. -/
  central : K

section NSLinear

variable {K : Type*} [CommRing K]

noncomputable instance instAddCommGroupNeveuSchwarz : AddCommGroup (NeveuSchwarz K) where
  zero := ⟨0, 0, 0⟩
  add x y := ⟨x.evenMode + y.evenMode, x.oddMode + y.oddMode, x.central + y.central⟩
  neg x := ⟨-x.evenMode, -x.oddMode, -x.central⟩
  sub x y := ⟨x.evenMode - y.evenMode, x.oddMode - y.oddMode, x.central - y.central⟩
  nsmul n x := ⟨n • x.evenMode, n • x.oddMode, n • x.central⟩
  zsmul z x := ⟨z • x.evenMode, z • x.oddMode, z • x.central⟩
  add_assoc _ _ _ := NeveuSchwarz.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := NeveuSchwarz.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := NeveuSchwarz.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul_zero _ := NeveuSchwarz.ext (zero_nsmul _) (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := NeveuSchwarz.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := NeveuSchwarz.ext (zero_zsmul _) (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := NeveuSchwarz.ext (SubNegMonoid.zsmul_succ' _ _)
    (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := NeveuSchwarz.ext (SubNegMonoid.zsmul_neg' _ _)
    (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := NeveuSchwarz.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := NeveuSchwarz.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := NeveuSchwarz.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _)

noncomputable instance instInhabitedNeveuSchwarz : Inhabited (NeveuSchwarz K) := ⟨0⟩

noncomputable instance instModuleNeveuSchwarz : Module K (NeveuSchwarz K) where
  smul r x := ⟨r • x.evenMode, r • x.oddMode, r • x.central⟩
  one_smul _ := NeveuSchwarz.ext (one_smul _ _) (one_smul _ _) (one_smul _ _)
  mul_smul _ _ _ := NeveuSchwarz.ext (mul_smul _ _ _) (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero _ := NeveuSchwarz.ext (smul_zero _) (smul_zero _) (smul_zero _)
  smul_add _ _ _ := NeveuSchwarz.ext (smul_add _ _ _) (smul_add _ _ _) (smul_add _ _ _)
  add_smul _ _ _ := NeveuSchwarz.ext (add_smul _ _ _) (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := NeveuSchwarz.ext (zero_smul _ _) (zero_smul _ _) (zero_smul _ _)

@[simp, grind =] theorem ns_zero_evenMode : (0 : NeveuSchwarz K).evenMode = 0 := rfl

@[simp, grind =] theorem ns_zero_oddMode : (0 : NeveuSchwarz K).oddMode = 0 := rfl

@[simp, grind =] theorem ns_zero_central : (0 : NeveuSchwarz K).central = 0 := rfl

@[simp, grind =] theorem ns_add_evenMode (x y : NeveuSchwarz K) :
    (x + y).evenMode = x.evenMode + y.evenMode := rfl

@[simp, grind =] theorem ns_add_oddMode (x y : NeveuSchwarz K) :
    (x + y).oddMode = x.oddMode + y.oddMode := rfl

@[simp, grind =] theorem ns_add_central (x y : NeveuSchwarz K) :
    (x + y).central = x.central + y.central := rfl

@[simp, grind =] theorem ns_neg_evenMode (x : NeveuSchwarz K) :
    (-x).evenMode = -x.evenMode := rfl

@[simp, grind =] theorem ns_neg_oddMode (x : NeveuSchwarz K) :
    (-x).oddMode = -x.oddMode := rfl

@[simp, grind =] theorem ns_neg_central (x : NeveuSchwarz K) :
    (-x).central = -x.central := rfl

@[simp, grind =] theorem ns_sub_evenMode (x y : NeveuSchwarz K) :
    (x - y).evenMode = x.evenMode - y.evenMode := rfl

@[simp, grind =] theorem ns_sub_oddMode (x y : NeveuSchwarz K) :
    (x - y).oddMode = x.oddMode - y.oddMode := rfl

@[simp, grind =] theorem ns_sub_central (x y : NeveuSchwarz K) :
    (x - y).central = x.central - y.central := rfl

@[simp, grind =] theorem ns_smul_evenMode (r : K) (x : NeveuSchwarz K) :
    (r • x).evenMode = r • x.evenMode := rfl

@[simp, grind =] theorem ns_smul_oddMode (r : K) (x : NeveuSchwarz K) :
    (r • x).oddMode = r • x.oddMode := rfl

@[simp, grind =] theorem ns_smul_central (r : K) (x : NeveuSchwarz K) :
    (r • x).central = r • x.central := rfl

@[simp, grind =] theorem ns_zsmul_evenMode (z : ℤ) (x : NeveuSchwarz K) :
    (z • x).evenMode = z • x.evenMode := rfl

@[simp, grind =] theorem ns_zsmul_oddMode (z : ℤ) (x : NeveuSchwarz K) :
    (z • x).oddMode = z • x.oddMode := rfl

@[simp, grind =] theorem ns_zsmul_central (z : ℤ) (x : NeveuSchwarz K) :
    (z • x).central = z • x.central := rfl

variable (K)

/-- Bosonic Virasoro generator `L_m` (`m ∈ ℤ`) of `NeveuSchwarz K`. -/
noncomputable def nsL (m : ℤ) : NeveuSchwarz K := ⟨Finsupp.single m 1, 0, 0⟩

theorem nsL_def (m : ℤ) : nsL K m = ⟨Finsupp.single m 1, 0, 0⟩ := rfl

@[simp, grind =] theorem nsL_evenMode (m : ℤ) : (nsL K m).evenMode = Finsupp.single m 1 := rfl

@[simp, grind =] theorem nsL_oddMode (m : ℤ) : (nsL K m).oddMode = 0 := rfl

@[simp, grind =] theorem nsL_central (m : ℤ) : (nsL K m).central = 0 := rfl

/-- Fermionic Neveu–Schwarz generator `G_{k + 1/2}` (`k ∈ ℤ`) of `NeveuSchwarz K`. -/
noncomputable def nsG (k : ℤ) : NeveuSchwarz K := ⟨0, Finsupp.single k 1, 0⟩

theorem nsG_def (k : ℤ) : nsG K k = ⟨0, Finsupp.single k 1, 0⟩ := rfl

@[simp, grind =] theorem nsG_evenMode (k : ℤ) : (nsG K k).evenMode = 0 := rfl

@[simp, grind =] theorem nsG_oddMode (k : ℤ) : (nsG K k).oddMode = Finsupp.single k 1 := rfl

@[simp, grind =] theorem nsG_central (k : ℤ) : (nsG K k).central = 0 := rfl

/-- Central generator `C` of `NeveuSchwarz K`. -/
def nsC : NeveuSchwarz K := ⟨0, 0, 1⟩

theorem nsC_def : nsC K = ⟨0, 0, 1⟩ := rfl

@[simp, grind =] theorem nsC_evenMode : (nsC K).evenMode = 0 := rfl

@[simp, grind =] theorem nsC_oddMode : (nsC K).oddMode = 0 := rfl

@[simp, grind =] theorem nsC_central : (nsC K).central = 1 := rfl

instance instNontrivialNeveuSchwarz [Nontrivial K] : Nontrivial (NeveuSchwarz K) :=
  ⟨⟨nsC K, 0, fun h ↦ one_ne_zero (congrArg NeveuSchwarz.central h)⟩⟩

/-- Canonical `K`-linear equivalence `(((ℤ →₀ K) × (ℤ →₀ K)) × K) ≃ₗ[K] NeveuSchwarz K`. -/
def nsOfFinsuppLinearEquiv : (((ℤ →₀ K) × (ℤ →₀ K)) × K) ≃ₗ[K] NeveuSchwarz K where
  toFun p := ⟨p.1.1, p.1.2, p.2⟩
  invFun x := ((x.evenMode, x.oddMode), x.central)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem nsOfFinsuppLinearEquiv_apply (p : ((ℤ →₀ K) × (ℤ →₀ K)) × K) :
    nsOfFinsuppLinearEquiv K p = ⟨p.1.1, p.1.2, p.2⟩ := rfl

variable {K}

private lemma ns_evenMode_sum {ι : Type*} (s : Finset ι) (f : ι → NeveuSchwarz K) :
    (∑ i ∈ s, f i).evenMode = ∑ i ∈ s, (f i).evenMode :=
  map_sum (((LinearMap.fst K (ℤ →₀ K) (ℤ →₀ K)).comp
    (LinearMap.fst K ((ℤ →₀ K) × (ℤ →₀ K)) K)).toAddMonoidHom.comp
    (nsOfFinsuppLinearEquiv K).symm.toAddMonoidHom) f s

private lemma ns_oddMode_sum {ι : Type*} (s : Finset ι) (f : ι → NeveuSchwarz K) :
    (∑ i ∈ s, f i).oddMode = ∑ i ∈ s, (f i).oddMode :=
  map_sum (((LinearMap.snd K (ℤ →₀ K) (ℤ →₀ K)).comp
    (LinearMap.fst K ((ℤ →₀ K) × (ℤ →₀ K)) K)).toAddMonoidHom.comp
    (nsOfFinsuppLinearEquiv K).symm.toAddMonoidHom) f s

private lemma ns_central_sum {ι : Type*} (s : Finset ι) (f : ι → NeveuSchwarz K) :
    (∑ i ∈ s, f i).central = ∑ i ∈ s, (f i).central :=
  map_sum ((LinearMap.snd K ((ℤ →₀ K) × (ℤ →₀ K)) K).toAddMonoidHom.comp
    (nsOfFinsuppLinearEquiv K).symm.toAddMonoidHom) f s

/-- Every element `x : NeveuSchwarz K` decomposes into finite sums of `nsL`, `nsG`, and `nsC`. -/
theorem eq_sum_nsL_add_nsG_add_nsC (x : NeveuSchwarz K) :
    x = x.evenMode.sum (fun m a ↦ a • nsL K m) +
      x.oddMode.sum (fun k b ↦ b • nsG K k) + x.central • nsC K := by
  refine NeveuSchwarz.ext ?_ ?_ ?_
  · simp only [ns_add_evenMode, ns_smul_evenMode, nsC_evenMode, smul_zero, add_zero, Finsupp.sum,
      ns_evenMode_sum]
    have h0 : ∑ k ∈ x.oddMode.support, x.oddMode k • (nsG K k).evenMode = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp
    rw [h0, add_zero]
    conv_lhs => rw [← Finsupp.sum_single x.evenMode, Finsupp.sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [nsL_evenMode, Finsupp.smul_single, smul_eq_mul, mul_one]
  · simp only [ns_add_oddMode, ns_smul_oddMode, nsC_oddMode, smul_zero, add_zero, Finsupp.sum,
      ns_oddMode_sum]
    have h0 : ∑ m ∈ x.evenMode.support, x.evenMode m • (nsL K m).oddMode = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by simp
    rw [h0, zero_add]
    conv_lhs => rw [← Finsupp.sum_single x.oddMode, Finsupp.sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [nsG_oddMode, Finsupp.smul_single, smul_eq_mul, mul_one]
  · simp [Finsupp.sum, ns_central_sum]

/-- Two `K`-linear maps out of `NeveuSchwarz K` coincide iff they agree on `nsL`, `nsG`, `nsC`. -/
theorem linearMap_ext_ns {M : Type*} [AddCommMonoid M] [Module K M]
    {f g : NeveuSchwarz K →ₗ[K] M}
    (hL : ∀ m : ℤ, f (nsL K m) = g (nsL K m))
    (hG : ∀ k : ℤ, f (nsG K k) = g (nsG K k))
    (hC : f (nsC K) = g (nsC K)) : f = g := by
  ext x
  rw [eq_sum_nsL_add_nsG_add_nsC x]
  simp only [map_add, map_smul, Finsupp.sum, map_sum, hC]
  congr 2
  · exact Finset.sum_congr rfl fun m _ ↦ by rw [hL m]
  · exact Finset.sum_congr rfl fun k _ ↦ by rw [hG k]

variable (K)

/-- Internal `ZMod 2`-grading on `NeveuSchwarz K` with even generators `nsL`, `nsC` and odd
generators `nsG`. -/
def neveuSchwarzGrading (i : ZMod 2) : Submodule K (NeveuSchwarz K) :=
  if i = 0 then
    { carrier := {x | x.oddMode = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by
        change a.oddMode = 0 at ha; change b.oddMode = 0 at hb
        change a.oddMode + b.oddMode = 0; simp [ha, hb]
      smul_mem' := fun r {x} hx ↦ by
        change x.oddMode = 0 at hx; change r • x.oddMode = 0; simp [hx] }
  else
    { carrier := {x | x.evenMode = 0 ∧ x.central = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun {a b} ha hb ↦
        ⟨by change a.evenMode + b.evenMode = 0; simp [ha.1, hb.1],
         by change a.central + b.central = 0; simp [ha.2, hb.2]⟩
      smul_mem' := fun r {x} hx ↦
        ⟨by change r • x.evenMode = 0; simp [hx.1],
         by change r • x.central = 0; simp [hx.2]⟩ }

@[simp, grind =] theorem mem_neveuSchwarzGrading_zero_iff {x : NeveuSchwarz K} :
    x ∈ neveuSchwarzGrading K 0 ↔ x.oddMode = 0 := Iff.rfl

@[simp, grind =] theorem mem_neveuSchwarzGrading_one_iff {x : NeveuSchwarz K} :
    x ∈ neveuSchwarzGrading K 1 ↔ x.evenMode = 0 ∧ x.central = 0 := by
  change x ∈ (if (1 : ZMod 2) = 0 then _ else _) ↔ _
  simp

theorem nsL_mem_grading_zero (m : ℤ) : nsL K m ∈ neveuSchwarzGrading K 0 := rfl

theorem nsC_mem_grading_zero : nsC K ∈ neveuSchwarzGrading K 0 := rfl

theorem nsG_mem_grading_one (k : ℤ) : nsG K k ∈ neveuSchwarzGrading K 1 := by simp

/-- Linear projection of `NeveuSchwarz K` onto its even piece `neveuSchwarzGrading K 0`. -/
def nsEvenLin : NeveuSchwarz K →ₗ[K] ↥(neveuSchwarzGrading K 0) where
  toFun x := ⟨⟨x.evenMode, 0, x.central⟩, rfl⟩
  map_add' _ _ := Subtype.ext (NeveuSchwarz.ext rfl (add_zero 0).symm rfl)
  map_smul' _ _ := Subtype.ext (NeveuSchwarz.ext rfl (smul_zero _).symm rfl)

/-- Linear projection of `NeveuSchwarz K` onto its odd piece `neveuSchwarzGrading K 1`. -/
def nsOddLin : NeveuSchwarz K →ₗ[K] ↥(neveuSchwarzGrading K 1) where
  toFun x := ⟨⟨0, x.oddMode, 0⟩, by simp⟩
  map_add' _ _ := Subtype.ext (NeveuSchwarz.ext (add_zero 0).symm rfl (add_zero 0).symm)
  map_smul' _ _ := Subtype.ext (NeveuSchwarz.ext (smul_zero _).symm rfl (smul_zero _).symm)

/-- Computable internal `ZMod 2`-decomposition `NeveuSchwarz K = NS_0 ⊕ NS_1`. -/
noncomputable instance instDecompositionNeveuSchwarzGrading :
    DirectSum.Decomposition (neveuSchwarzGrading K) :=
  DirectSum.Decomposition.ofLinearMap (neveuSchwarzGrading K)
    ((DirectSum.lof K (ZMod 2) (fun i ↦ ↥(neveuSchwarzGrading K i)) 0).comp (nsEvenLin K) +
      (DirectSum.lof K (ZMod 2) (fun i ↦ ↥(neveuSchwarzGrading K i)) 1).comp (nsOddLin K))
    (LinearMap.ext fun x ↦ by
      simp only [LinearMap.add_apply, map_add, LinearMap.comp_apply, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply]
      exact NeveuSchwarz.ext (add_zero _) (zero_add _) (add_zero _))
    (DirectSum.linearMap_ext K fun i ↦ LinearMap.ext fun y ↦ by
      simp only [LinearMap.add_apply, LinearMap.comp_apply, DirectSum.coeLinearMap_lof,
        LinearMap.id_apply]
      rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl
      · have hy : y.1.oddMode = 0 := (mem_neveuSchwarzGrading_zero_iff K).mp y.2
        have h0 : nsEvenLin K y.1 = y := Subtype.ext (NeveuSchwarz.ext rfl hy.symm rfl)
        have h1 : nsOddLin K y.1 = 0 := Subtype.ext (NeveuSchwarz.ext rfl hy rfl)
        rw [h0, h1, map_zero, add_zero]
      · have hy := (mem_neveuSchwarzGrading_one_iff K).mp y.2
        have h0 : nsEvenLin K y.1 = 0 := Subtype.ext (NeveuSchwarz.ext hy.1 rfl hy.2)
        have h1 : nsOddLin K y.1 = y := Subtype.ext (NeveuSchwarz.ext hy.1.symm rfl hy.2.symm)
        rw [h0, h1, map_zero, zero_add])

end NSLinear

/-! ### 2. Three-Parameter Superbracket and Sharp Graded Jacobi Theorem -/

/-- Half-integer mode value `r_k = k + 1 / 2 ∈ ℚ` attached to `nsG K k` (`k ∈ ℤ`). -/
def halfIntVal (k : ℤ) : ℚ := (k : ℚ) + 1 / 2

@[simp, grind =] theorem halfIntVal_apply (k : ℤ) : halfIntVal k = (k : ℚ) + 1 / 2 := rfl

/-- Weight coefficient `m / 2 - (k + 1 / 2) ∈ ℚ` in `[L_m, G_{k + 1/2}]`. -/
def nsLGWeight (m k : ℤ) : ℚ := (m : ℚ) / 2 - halfIntVal k

@[simp, grind =] theorem nsLGWeight_apply (m k : ℤ) :
    nsLGWeight m k = (m : ℚ) / 2 - halfIntVal k := rfl

/-- Odd central cocycle polynomial `(k + 1 / 2)² - 1 / 4 = k * (k + 1) ∈ ℚ` in
`{G_{k + 1/2}, G_{l + 1/2}}`. -/
def nsGModeCocycle (k : ℤ) : ℚ := halfIntVal k ^ 2 - 1 / 4

@[grind =] theorem nsGModeCocycle_apply (k : ℤ) :
    nsGModeCocycle k = halfIntVal k ^ 2 - 1 / 4 := rfl

theorem nsGModeCocycle_eq_mul (k : ℤ) : nsGModeCocycle k = (k : ℚ) * ((k : ℚ) + 1) := by
  rw [nsGModeCocycle_apply, halfIntVal_apply]; ring

@[simp, grind =] theorem nsGModeCocycle_zero : nsGModeCocycle 0 = 0 := by
  rw [nsGModeCocycle_eq_mul]; norm_num

@[simp, grind =] theorem nsGModeCocycle_neg_one : nsGModeCocycle (-1) = 0 := by
  rw [nsGModeCocycle_eq_mul]; norm_num

@[simp, grind =] theorem nsGModeCocycle_one : nsGModeCocycle 1 = 2 := by
  rw [nsGModeCocycle_eq_mul]; norm_num

@[simp, grind =] theorem nsGModeCocycle_neg_two : nsGModeCocycle (-2) = 2 := by
  rw [nsGModeCocycle_eq_mul]; norm_num

theorem nsGModeCocycle_symm {k l : ℤ} (h : k + l + 1 = 0) :
    nsGModeCocycle l = nsGModeCocycle k := by
  have hl : (l : ℚ) = -(k : ℚ) - 1 := by exact_mod_cast (show l = -k - 1 by omega)
  rw [nsGModeCocycle_eq_mul, nsGModeCocycle_eq_mul, hl]; ring

section DeformedBracket

variable (K : Type*) [CommRing K] [Algebra ℚ K]

/-- Unbundled three-parameter Neveu–Schwarz bracket formula on `NeveuSchwarz K`. -/
noncomputable def nsBracketRaw (αL κL κC : K) (x y : NeveuSchwarz K) : NeveuSchwarz K where
  evenMode :=
    (x.evenMode.sum fun m a ↦
      y.evenMode.sum fun n b ↦ ((m - n : ℤ) • (a * b)) • Finsupp.single (m + n) 1) +
    (x.oddMode.sum fun k a ↦
      y.oddMode.sum fun l b ↦ (κL * (a * b)) • Finsupp.single (k + l + 1) 1)
  oddMode :=
    (x.evenMode.sum fun m a ↦
      y.oddMode.sum fun k b ↦
        (algebraMap ℚ K (nsLGWeight m k) * (a * b)) • Finsupp.single (m + k) 1) -
    (x.oddMode.sum fun k a ↦
      y.evenMode.sum fun m b ↦
        (algebraMap ℚ K (nsLGWeight m k) * (a * b)) • Finsupp.single (m + k) 1)
  central :=
    (x.evenMode.sum fun m a ↦
      (a * y.evenMode (-m)) * (algebraMap ℚ K ((m : ℚ) ^ 3 - m) * αL)) +
    (x.oddMode.sum fun k a ↦
      (a * y.oddMode (-k - 1)) * (algebraMap ℚ K (nsGModeCocycle k) * κC))

lemma nsBracketRaw_add_left (αL κL κC : K) (x₁ x₂ y : NeveuSchwarz K) :
    nsBracketRaw K αL κL κC (x₁ + x₂) y =
      nsBracketRaw K αL κL κC x₁ y + nsBracketRaw K αL κL κC x₂ y := by
  refine NeveuSchwarz.ext ?_ ?_ ?_
  · simp only [ns_add_evenMode, ns_add_oddMode, nsBracketRaw]
    have h1 : (x₁.evenMode + x₂.evenMode).sum (fun m a ↦
        y.evenMode.sum fun n b ↦ ((m - n : ℤ) • (a * b)) • Finsupp.single (m + n) (1 : K)) =
      (x₁.evenMode.sum fun m a ↦
        y.evenMode.sum fun n b ↦ ((m - n : ℤ) • (a * b)) • Finsupp.single (m + n) (1 : K)) +
      (x₂.evenMode.sum fun m a ↦
        y.evenMode.sum fun n b ↦ ((m - n : ℤ) • (a * b)) • Finsupp.single (m + n) (1 : K)) := by
      refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ ?_
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun _ _ ↦ by rw [add_mul, smul_add, add_smul]
    have h2 : (x₁.oddMode + x₂.oddMode).sum (fun k a ↦
        y.oddMode.sum fun l b ↦ (κL * (a * b)) • Finsupp.single (k + l + 1) (1 : K)) =
      (x₁.oddMode.sum fun k a ↦
        y.oddMode.sum fun l b ↦ (κL * (a * b)) • Finsupp.single (k + l + 1) (1 : K)) +
      (x₂.oddMode.sum fun k a ↦
        y.oddMode.sum fun l b ↦ (κL * (a * b)) • Finsupp.single (k + l + 1) (1 : K)) := by
      refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ ?_
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun _ _ ↦ by rw [add_mul, mul_add, add_smul]
    rw [h1, h2]; abel
  · simp only [ns_add_evenMode, ns_add_oddMode, nsBracketRaw]
    have h1 : (x₁.evenMode + x₂.evenMode).sum (fun m a ↦
        y.oddMode.sum fun k b ↦
          (algebraMap ℚ K (nsLGWeight m k) * (a * b)) • Finsupp.single (m + k) (1 : K)) =
      (x₁.evenMode.sum fun m a ↦
        y.oddMode.sum fun k b ↦
          (algebraMap ℚ K (nsLGWeight m k) * (a * b)) • Finsupp.single (m + k) (1 : K)) +
      (x₂.evenMode.sum fun m a ↦
        y.oddMode.sum fun k b ↦
          (algebraMap ℚ K (nsLGWeight m k) * (a * b)) • Finsupp.single (m + k) (1 : K)) := by
      refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ ?_
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun _ _ ↦ by rw [add_mul, mul_add, add_smul]
    have h2 : (x₁.oddMode + x₂.oddMode).sum (fun k a ↦
        y.evenMode.sum fun m b ↦
          (algebraMap ℚ K (nsLGWeight m k) * (a * b)) • Finsupp.single (m + k) (1 : K)) =
      (x₁.oddMode.sum fun k a ↦
        y.evenMode.sum fun m b ↦
          (algebraMap ℚ K (nsLGWeight m k) * (a * b)) • Finsupp.single (m + k) (1 : K)) +
      (x₂.oddMode.sum fun k a ↦
        y.evenMode.sum fun m b ↦
          (algebraMap ℚ K (nsLGWeight m k) * (a * b)) • Finsupp.single (m + k) (1 : K)) := by
      refine Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ ?_
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun _ _ ↦ by rw [add_mul, mul_add, add_smul]
    rw [h1, h2]; abel
  · simp only [ns_add_evenMode, ns_add_oddMode, ns_add_central, nsBracketRaw]
    have h1 := Finsupp.sum_add_index' (f := x₁.evenMode) (g := x₂.evenMode)
      (h := fun m a ↦ (a * y.evenMode (-m)) * (algebraMap ℚ K ((m : ℚ) ^ 3 - m) * αL))
      (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)
    have h2 := Finsupp.sum_add_index' (f := x₁.oddMode) (g := x₂.oddMode)
      (h := fun k a ↦ (a * y.oddMode (-k - 1)) * (algebraMap ℚ K (nsGModeCocycle k) * κC))
      (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)
    rw [h1, h2]; ring

lemma nsBracketRaw_add_right (αL κL κC : K) (x y₁ y₂ : NeveuSchwarz K) :
    nsBracketRaw K αL κL κC x (y₁ + y₂) =
      nsBracketRaw K αL κL κC x y₁ + nsBracketRaw K αL κL κC x y₂ := by
  refine NeveuSchwarz.ext ?_ ?_ ?_
  · simp only [ns_add_evenMode, ns_add_oddMode, nsBracketRaw]
    have h1 : x.evenMode.sum (fun m a ↦
        (y₁.evenMode + y₂.evenMode).sum fun n b ↦
          ((m - n : ℤ) • (a * b)) • Finsupp.single (m + n) (1 : K)) =
      (x.evenMode.sum fun m a ↦
        y₁.evenMode.sum fun n b ↦ ((m - n : ℤ) • (a * b)) • Finsupp.single (m + n) (1 : K)) +
      (x.evenMode.sum fun m a ↦
        y₂.evenMode.sum fun n b ↦ ((m - n : ℤ) • (a * b)) • Finsupp.single (m + n) (1 : K)) := by
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun _ _ ↦
        Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by rw [mul_add, smul_add, add_smul]
    have h2 : x.oddMode.sum (fun k a ↦
        (y₁.oddMode + y₂.oddMode).sum fun l b ↦
          (κL * (a * b)) • Finsupp.single (k + l + 1) (1 : K)) =
      (x.oddMode.sum fun k a ↦
        y₁.oddMode.sum fun l b ↦ (κL * (a * b)) • Finsupp.single (k + l + 1) (1 : K)) +
      (x.oddMode.sum fun k a ↦
        y₂.oddMode.sum fun l b ↦ (κL * (a * b)) • Finsupp.single (k + l + 1) (1 : K)) := by
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun _ _ ↦
        Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by rw [mul_add, mul_add, add_smul]
    rw [h1, h2]; abel
  · simp only [ns_add_evenMode, ns_add_oddMode, nsBracketRaw]
    have h1 : x.evenMode.sum (fun m a ↦
        (y₁.oddMode + y₂.oddMode).sum fun k b ↦
          (algebraMap ℚ K (nsLGWeight m k) * (a * b)) • Finsupp.single (m + k) (1 : K)) =
      (x.evenMode.sum fun m a ↦
        y₁.oddMode.sum fun k b ↦
          (algebraMap ℚ K (nsLGWeight m k) * (a * b)) • Finsupp.single (m + k) (1 : K)) +
      (x.evenMode.sum fun m a ↦
        y₂.oddMode.sum fun k b ↦
          (algebraMap ℚ K (nsLGWeight m k) * (a * b)) • Finsupp.single (m + k) (1 : K)) := by
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun _ _ ↦
        Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by rw [mul_add, mul_add, add_smul]
    have h2 : x.oddMode.sum (fun k a ↦
        (y₁.evenMode + y₂.evenMode).sum fun m b ↦
          (algebraMap ℚ K (nsLGWeight m k) * (a * b)) • Finsupp.single (m + k) (1 : K)) =
      (x.oddMode.sum fun k a ↦
        y₁.evenMode.sum fun m b ↦
          (algebraMap ℚ K (nsLGWeight m k) * (a * b)) • Finsupp.single (m + k) (1 : K)) +
      (x.oddMode.sum fun k a ↦
        y₂.evenMode.sum fun m b ↦
          (algebraMap ℚ K (nsLGWeight m k) * (a * b)) • Finsupp.single (m + k) (1 : K)) := by
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun _ _ ↦
        Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by rw [mul_add, mul_add, add_smul]
    rw [h1, h2]; abel
  · simp only [ns_add_evenMode, ns_add_oddMode, ns_add_central, nsBracketRaw]
    have h1 : (x.evenMode.sum fun m a ↦
        (a * (y₁.evenMode + y₂.evenMode) (-m)) * (algebraMap ℚ K ((m : ℚ) ^ 3 - m) * αL)) =
      (x.evenMode.sum fun m a ↦
        (a * y₁.evenMode (-m)) * (algebraMap ℚ K ((m : ℚ) ^ 3 - m) * αL)) +
      (x.evenMode.sum fun m a ↦
        (a * y₂.evenMode (-m)) * (algebraMap ℚ K ((m : ℚ) ^ 3 - m) * αL)) := by
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun _ _ ↦ by rw [Finsupp.add_apply]; ring
    have h2 : (x.oddMode.sum fun k a ↦
        (a * (y₁.oddMode + y₂.oddMode) (-k - 1)) * (algebraMap ℚ K (nsGModeCocycle k) * κC)) =
      (x.oddMode.sum fun k a ↦
        (a * y₁.oddMode (-k - 1)) * (algebraMap ℚ K (nsGModeCocycle k) * κC)) +
      (x.oddMode.sum fun k a ↦
        (a * y₂.oddMode (-k - 1)) * (algebraMap ℚ K (nsGModeCocycle k) * κC)) := by
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun _ _ ↦ by rw [Finsupp.add_apply]; ring
    rw [h1, h2]; ring

lemma nsBracketRaw_smul_left (αL κL κC r : K) (x y : NeveuSchwarz K) :
    nsBracketRaw K αL κL κC (r • x) y = r • nsBracketRaw K αL κL κC x y := by
  refine NeveuSchwarz.ext ?_ ?_ ?_
  · simp only [ns_smul_evenMode, ns_smul_oddMode, nsBracketRaw]
    rw [smul_add, Finsupp.smul_sum, Finsupp.smul_sum,
      Finsupp.sum_smul_index' (g := x.evenMode) (fun _ ↦ by simp),
      Finsupp.sum_smul_index' (g := x.oddMode) (fun _ ↦ by simp)]
    congr 1
    · refine Finsupp.sum_congr fun m _ ↦ ?_
      rw [Finsupp.smul_sum]
      exact Finsupp.sum_congr fun n _ ↦ by
        rw [smul_eq_mul, mul_assoc, ← smul_eq_mul r, smul_comm (m - n : ℤ) r, smul_assoc]
    · refine Finsupp.sum_congr fun k _ ↦ ?_
      rw [Finsupp.smul_sum]
      exact Finsupp.sum_congr fun l _ ↦ by
        rw [smul_eq_mul, smul_smul]; congr 1; ring
  · simp only [ns_smul_evenMode, ns_smul_oddMode, nsBracketRaw]
    rw [smul_sub, Finsupp.smul_sum, Finsupp.smul_sum,
      Finsupp.sum_smul_index' (g := x.evenMode) (fun _ ↦ by simp),
      Finsupp.sum_smul_index' (g := x.oddMode) (fun _ ↦ by simp)]
    congr 1
    · refine Finsupp.sum_congr fun m _ ↦ ?_
      rw [Finsupp.smul_sum]
      exact Finsupp.sum_congr fun k _ ↦ by
        rw [smul_eq_mul, smul_smul]; congr 1; ring
    · refine Finsupp.sum_congr fun k _ ↦ ?_
      rw [Finsupp.smul_sum]
      exact Finsupp.sum_congr fun m _ ↦ by
        rw [smul_eq_mul, smul_smul]; congr 1; ring
  · simp only [ns_smul_evenMode, ns_smul_oddMode, ns_smul_central, smul_eq_mul, nsBracketRaw]
    rw [mul_add, Finsupp.mul_sum, Finsupp.mul_sum,
      Finsupp.sum_smul_index' (g := x.evenMode) (fun _ ↦ by simp),
      Finsupp.sum_smul_index' (g := x.oddMode) (fun _ ↦ by simp)]
    congr 1
    · exact Finsupp.sum_congr fun _ _ ↦ by simp only [smul_eq_mul]; ring
    · exact Finsupp.sum_congr fun _ _ ↦ by simp only [smul_eq_mul]; ring

lemma nsBracketRaw_smul_right (αL κL κC r : K) (x y : NeveuSchwarz K) :
    nsBracketRaw K αL κL κC x (r • y) = r • nsBracketRaw K αL κL κC x y := by
  refine NeveuSchwarz.ext ?_ ?_ ?_
  · simp only [ns_smul_evenMode, ns_smul_oddMode, nsBracketRaw]
    rw [smul_add, Finsupp.smul_sum, Finsupp.smul_sum]
    congr 1
    · refine Finsupp.sum_congr fun m _ ↦ ?_
      rw [Finsupp.smul_sum, Finsupp.sum_smul_index' (g := y.evenMode) (fun _ ↦ by simp)]
      exact Finsupp.sum_congr fun n _ ↦ by
        rw [smul_eq_mul, ← mul_left_comm r (x.evenMode m) (y.evenMode n), ← smul_eq_mul r,
          smul_comm (m - n : ℤ) r, smul_assoc]
    · refine Finsupp.sum_congr fun k _ ↦ ?_
      rw [Finsupp.smul_sum, Finsupp.sum_smul_index' (g := y.oddMode) (fun _ ↦ by simp)]
      exact Finsupp.sum_congr fun l _ ↦ by
        rw [smul_eq_mul, smul_smul]; congr 1; ring
  · simp only [ns_smul_evenMode, ns_smul_oddMode, nsBracketRaw]
    rw [smul_sub, Finsupp.smul_sum, Finsupp.smul_sum]
    congr 1
    · refine Finsupp.sum_congr fun m _ ↦ ?_
      rw [Finsupp.smul_sum, Finsupp.sum_smul_index' (g := y.oddMode) (fun _ ↦ by simp)]
      exact Finsupp.sum_congr fun k _ ↦ by
        rw [smul_eq_mul, smul_smul]; congr 1; ring
    · refine Finsupp.sum_congr fun k _ ↦ ?_
      rw [Finsupp.smul_sum, Finsupp.sum_smul_index' (g := y.evenMode) (fun _ ↦ by simp)]
      exact Finsupp.sum_congr fun m _ ↦ by
        rw [smul_eq_mul, smul_smul]; congr 1; ring
  · simp only [ns_smul_evenMode, ns_smul_oddMode, ns_smul_central, smul_eq_mul, nsBracketRaw]
    rw [mul_add, Finsupp.mul_sum, Finsupp.mul_sum]
    congr 1
    · exact Finsupp.sum_congr fun _ _ ↦ by simp only [Finsupp.smul_apply, smul_eq_mul]; ring
    · exact Finsupp.sum_congr fun _ _ ↦ by simp only [Finsupp.smul_apply, smul_eq_mul]; ring

/-- Three-parameter `K`-bilinear Neveu–Schwarz bracket `B_{αL, κL, κC}` on `NeveuSchwarz K`. -/
noncomputable def deformedNSBracket (αL κL κC : K) :
    NeveuSchwarz K →ₗ[K] NeveuSchwarz K →ₗ[K] NeveuSchwarz K :=
  LinearMap.mk₂ K (nsBracketRaw K αL κL κC)
    (nsBracketRaw_add_left K αL κL κC) (nsBracketRaw_smul_left K αL κL κC)
    (nsBracketRaw_add_right K αL κL κC) (nsBracketRaw_smul_right K αL κL κC)

theorem deformedNSBracket_def (αL κL κC : K) (x y : NeveuSchwarz K) :
    deformedNSBracket K αL κL κC x y =
      ⟨(x.evenMode.sum fun m a ↦
          y.evenMode.sum fun n b ↦ ((m - n : ℤ) • (a * b)) • Finsupp.single (m + n) 1) +
        (x.oddMode.sum fun k a ↦
          y.oddMode.sum fun l b ↦ (κL * (a * b)) • Finsupp.single (k + l + 1) 1),
       (x.evenMode.sum fun m a ↦
          y.oddMode.sum fun k b ↦
            (algebraMap ℚ K (nsLGWeight m k) * (a * b)) • Finsupp.single (m + k) 1) -
        (x.oddMode.sum fun k a ↦
          y.evenMode.sum fun m b ↦
            (algebraMap ℚ K (nsLGWeight m k) * (a * b)) • Finsupp.single (m + k) 1),
       (x.evenMode.sum fun m a ↦
          (a * y.evenMode (-m)) * (algebraMap ℚ K ((m : ℚ) ^ 3 - m) * αL)) +
        (x.oddMode.sum fun k a ↦
          (a * y.oddMode (-k - 1)) * (algebraMap ℚ K (nsGModeCocycle k) * κC))⟩ := rfl

@[simp, grind =] theorem deformedNSBracket_nsC_left (αL κL κC : K) (y : NeveuSchwarz K) :
    deformedNSBracket K αL κL κC (nsC K) y = 0 := by
  rw [deformedNSBracket_def]; ext <;> simp

@[simp, grind =] theorem deformedNSBracket_nsC_right (αL κL κC : K) (x : NeveuSchwarz K) :
    deformedNSBracket K αL κL κC x (nsC K) = 0 := by
  rw [deformedNSBracket_def]
  refine NeveuSchwarz.ext ?_ ?_ ?_ <;> simp [Finsupp.sum]

@[simp, grind =] theorem deformedNSBracket_nsL_nsL (αL κL κC : K) (m n : ℤ) :
    deformedNSBracket K αL κL κC (nsL K m) (nsL K n) =
      (m - n : ℤ) • nsL K (m + n) +
        if m + n = 0 then (algebraMap ℚ K ((m : ℚ) ^ 3 - m) * αL) • nsC K else 0 := by
  rw [deformedNSBracket_def]
  refine NeveuSchwarz.ext ?_ ?_ ?_
  · simp only [nsL_evenMode, nsL_oddMode]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      Finsupp.sum_zero_index, add_zero, mul_one, smul_assoc, one_smul]
    split_ifs <;> simp
  · split_ifs <;> simp [Finsupp.sum]
  · simp only [nsL_evenMode, nsL_oddMode]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_zero_index, add_zero, one_mul]
    by_cases hmn : m + n = 0
    · simp [show n = -m by omega]
    · simp [hmn, Finsupp.single_eq_of_ne (show -m ≠ n by omega)]

@[simp, grind =] theorem deformedNSBracket_nsL_nsG (αL κL κC : K) (m k : ℤ) :
    deformedNSBracket K αL κL κC (nsL K m) (nsG K k) =
      algebraMap ℚ K (nsLGWeight m k) • nsG K (m + k) := by
  rw [deformedNSBracket_def]
  refine NeveuSchwarz.ext ?_ ?_ ?_
  · simp [Finsupp.sum]
  · simp only [nsL_evenMode, nsL_oddMode, nsG_evenMode, nsG_oddMode, ns_smul_oddMode]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      Finsupp.sum_zero_index, sub_zero, mul_one, mul_one]
  · simp only [nsL_evenMode, nsL_oddMode, nsG_evenMode, nsG_oddMode, ns_smul_central]
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_zero_index]
    simp

@[simp, grind =] theorem deformedNSBracket_nsG_nsL (αL κL κC : K) (k m : ℤ) :
    deformedNSBracket K αL κL κC (nsG K k) (nsL K m) =
      -(algebraMap ℚ K (nsLGWeight m k) • nsG K (m + k)) := by
  rw [deformedNSBracket_def]
  refine NeveuSchwarz.ext ?_ ?_ ?_
  · simp only [nsL_evenMode, nsL_oddMode, nsG_evenMode, nsG_oddMode, ns_neg_evenMode,
      ns_smul_evenMode]
    rw [Finsupp.sum_zero_index, Finsupp.sum_single_index (by simp), Finsupp.sum_zero_index,
      add_zero, smul_zero, neg_zero]
  · simp only [nsL_evenMode, nsL_oddMode, nsG_evenMode, nsG_oddMode, ns_neg_oddMode,
      ns_smul_oddMode]
    rw [Finsupp.sum_zero_index, Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp), zero_sub, mul_one, mul_one]
  · simp only [nsL_evenMode, nsL_oddMode, nsG_evenMode, nsG_oddMode, ns_neg_central,
      ns_smul_central]
    rw [Finsupp.sum_zero_index, Finsupp.sum_single_index (by simp)]
    simp

@[simp, grind =] theorem deformedNSBracket_nsG_nsG (αL κL κC : K) (k l : ℤ) :
    deformedNSBracket K αL κL κC (nsG K k) (nsG K l) =
      κL • nsL K (k + l + 1) +
        if k + l + 1 = 0 then (algebraMap ℚ K (nsGModeCocycle k) * κC) • nsC K else 0 := by
  rw [deformedNSBracket_def]
  refine NeveuSchwarz.ext ?_ ?_ ?_
  · simp only [nsG_evenMode, nsG_oddMode]
    rw [Finsupp.sum_zero_index, Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp), zero_add, mul_one, mul_one]
    split_ifs <;> simp
  · split_ifs <;> simp [Finsupp.sum]
  · simp only [nsG_evenMode, nsG_oddMode]
    rw [Finsupp.sum_zero_index, Finsupp.sum_single_index (by simp), zero_add, one_mul]
    by_cases hkl : k + l + 1 = 0
    · simp only [hkl, ↓reduceIte]
      simp [show l = -k - 1 by omega]
    · simp [hkl, Finsupp.single_eq_of_ne (show -k - 1 ≠ l by omega)]

/-- `deformedNSBracket K αL κL κC` preserves the `ZMod 2`-grading for all `αL, κL, κC : K`. -/
theorem deformedNSBracket_mem_grading (αL κL κC : K) {i j : ZMod 2} {x y : NeveuSchwarz K}
    (hx : x ∈ neveuSchwarzGrading K i) (hy : y ∈ neveuSchwarzGrading K j) :
    deformedNSBracket K αL κL κC x y ∈ neveuSchwarzGrading K (i + j) := by
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
  · rw [zero_add, mem_neveuSchwarzGrading_zero_iff] at *
    rw [deformedNSBracket_def]
    simp [hx, hy, Finsupp.sum]
  · have hy' : y.evenMode = 0 ∧ y.central = 0 := (mem_neveuSchwarzGrading_one_iff K).mp hy
    have hx' : x.oddMode = 0 := (mem_neveuSchwarzGrading_zero_iff K).mp hx
    rw [zero_add, mem_neveuSchwarzGrading_one_iff, deformedNSBracket_def]
    simp [hx', hy'.1, Finsupp.sum]
  · have hx' : x.evenMode = 0 ∧ x.central = 0 := (mem_neveuSchwarzGrading_one_iff K).mp hx
    have hy' : y.oddMode = 0 := (mem_neveuSchwarzGrading_zero_iff K).mp hy
    rw [add_zero, mem_neveuSchwarzGrading_one_iff, deformedNSBracket_def]
    simp [hx'.1, hy', Finsupp.sum]
  · have hx' : x.evenMode = 0 ∧ x.central = 0 := (mem_neveuSchwarzGrading_one_iff K).mp hx
    have hy' : y.evenMode = 0 ∧ y.central = 0 := (mem_neveuSchwarzGrading_one_iff K).mp hy
    rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_neveuSchwarzGrading_zero_iff,
      deformedNSBracket_def]
    simp [hx'.1, hy'.1, Finsupp.sum]

omit [Algebra ℚ K] in
/-- Helper reducing a bilinear equality `Φ x y = Ψ x y` on homogeneous elements to basis pairs. -/
private lemma nsBilin_eq_of_basis {M : Type*} [AddCommGroup M] [Module K M]
    (Φ Ψ : NeveuSchwarz K →ₗ[K] NeveuSchwarz K →ₗ[K] M)
    (hC_l : ∀ y, Φ (nsC K) y = Ψ (nsC K) y)
    (hC_r : ∀ x, Φ x (nsC K) = Ψ x (nsC K))
    {i j : ZMod 2} {x y : NeveuSchwarz K}
    (hx : x ∈ neveuSchwarzGrading K i) (hy : y ∈ neveuSchwarzGrading K j)
    (hLL : i = 0 → j = 0 → ∀ m n, Φ (nsL K m) (nsL K n) = Ψ (nsL K m) (nsL K n))
    (hLG : i = 0 → j = 1 → ∀ m k, Φ (nsL K m) (nsG K k) = Ψ (nsL K m) (nsG K k))
    (hGL : i = 1 → j = 0 → ∀ k m, Φ (nsG K k) (nsL K m) = Ψ (nsG K k) (nsL K m))
    (hGG : i = 1 → j = 1 → ∀ k l, Φ (nsG K k) (nsG K l) = Ψ (nsG K k) (nsG K l)) :
    Φ x y = Ψ x y := by
  let Δ : NeveuSchwarz K →ₗ[K] NeveuSchwarz K →ₗ[K] M := Φ - Ψ
  suffices h0 : Δ x y = 0 from sub_eq_zero.mp h0
  have hdC_l : ∀ w, Δ (nsC K) w = 0 := fun w ↦ sub_eq_zero.mpr (hC_l w)
  have hdC_r : ∀ w, Δ w (nsC K) = 0 := fun w ↦ sub_eq_zero.mpr (hC_r w)
  have heven : ∀ w ∈ neveuSchwarzGrading K 0,
      w = w.evenMode.sum (fun m a ↦ a • nsL K m) + w.central • nsC K := fun w hw ↦ by
    have h := eq_sum_nsL_add_nsG_add_nsC w
    rwa [(mem_neveuSchwarzGrading_zero_iff K).mp hw, Finsupp.sum_zero_index, add_zero] at h
  have hodd : ∀ w ∈ neveuSchwarzGrading K 1,
      w = w.oddMode.sum (fun k a ↦ a • nsG K k) := fun w hw ↦ by
    have h := eq_sum_nsL_add_nsG_add_nsC w
    have hw1 := (mem_neveuSchwarzGrading_one_iff K).mp hw
    rwa [hw1.1, hw1.2, Finsupp.sum_zero_index, zero_add, zero_smul, add_zero] at h
  rcases Superalgebra.eq_zero_or_eq_one i with rfl | rfl <;>
    rcases Superalgebra.eq_zero_or_eq_one j with rfl | rfl
  · rw [heven x hx, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hdC_l,
      smul_zero, add_zero, Finsupp.sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [LinearMap.map_smul₂, heven y hy, map_add, map_smul, hdC_r,
      smul_zero, add_zero, Finsupp.sum, map_sum]
    rw [Finset.sum_eq_zero fun n _ ↦ by
      rw [map_smul, show Δ (nsL K m) (nsL K n) = 0 from sub_eq_zero.mpr (hLL rfl rfl m n),
        smul_zero], smul_zero]
  · rw [heven x hx, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hdC_l,
      smul_zero, add_zero, Finsupp.sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [LinearMap.map_smul₂, hodd y hy, Finsupp.sum, map_sum]
    rw [Finset.sum_eq_zero fun k _ ↦ by
      rw [map_smul, show Δ (nsL K m) (nsG K k) = 0 from sub_eq_zero.mpr (hLG rfl rfl m k),
        smul_zero], smul_zero]
  · rw [hodd x hx, Finsupp.sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [LinearMap.map_smul₂, heven y hy, map_add, map_smul, hdC_r,
      smul_zero, add_zero, Finsupp.sum, map_sum]
    rw [Finset.sum_eq_zero fun m _ ↦ by
      rw [map_smul, show Δ (nsG K k) (nsL K m) = 0 from sub_eq_zero.mpr (hGL rfl rfl k m),
        smul_zero], smul_zero]
  · rw [hodd x hx, Finsupp.sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [LinearMap.map_smul₂, hodd y hy, Finsupp.sum, map_sum]
    rw [Finset.sum_eq_zero fun l _ ↦ by
      rw [map_smul, show Δ (nsG K k) (nsG K l) = 0 from sub_eq_zero.mpr (hGG rfl rfl k l),
        smul_zero], smul_zero]

/-- `deformedNSBracket K αL κL κC` satisfies Koszul graded skew-symmetry for all
`αL, κL, κC : K`. -/
theorem deformedNSBracket_skew (αL κL κC : K) {i j : ZMod 2} {x y : NeveuSchwarz K}
    (hx : x ∈ neveuSchwarzGrading K i) (hy : y ∈ neveuSchwarzGrading K j) :
    deformedNSBracket K αL κL κC x y =
      -(Superalgebra.koszulSign i j • deformedNSBracket K αL κL κC y x) := by
  let B := deformedNSBracket K αL κL κC
  let Ψ : NeveuSchwarz K →ₗ[K] NeveuSchwarz K →ₗ[K] NeveuSchwarz K :=
    LinearMap.mk₂ K (fun u v ↦ -(Superalgebra.koszulSign i j • B v u))
      (fun _ _ _ ↦ by simp only [map_add, smul_add, neg_add_rev]; abel)
      (fun r u v ↦ by
        rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h <;> simp [h])
      (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, smul_add, neg_add_rev]; abel)
      (fun r u v ↦ by
        rcases Int.units_eq_one_or (Superalgebra.koszulSign i j) with h | h <;> simp [h])
  change B x y = Ψ x y
  refine nsBilin_eq_of_basis K B Ψ (fun _ ↦ by simp [B, Ψ]) (fun _ ↦ by simp [B, Ψ]) hx hy
    (fun hi hj m n ↦ ?_) (fun hi hj m k ↦ ?_) (fun hi hj k m ↦ ?_) (fun hi hj k l ↦ ?_)
  · subst hi hj; dsimp [B, Ψ]
    rw [Superalgebra.koszulSign_zero_left, one_smul, deformedNSBracket_nsL_nsL,
      deformedNSBracket_nsL_nsL, neg_add, add_comm n m]
    congr 1
    · rw [← neg_smul, neg_sub]
    · by_cases hmn : m + n = 0
      · have hn : (n : ℚ) = -(m : ℚ) := by exact_mod_cast (show n = -m by omega)
        simp only [hmn, ↓reduceIte, hn]
        rw [← neg_smul]; congr 1
        have hcube : (-(m : ℚ)) ^ 3 - -(m : ℚ) = -((m : ℚ) ^ 3 - m) := by ring
        rw [hcube, map_neg, neg_mul, neg_neg]
      · simp [hmn]
  · subst hi hj; dsimp [B, Ψ]; simp [Superalgebra.koszulSign_zero_left]
  · subst hi hj; dsimp [B, Ψ]; simp [Superalgebra.koszulSign_zero_right]
  · subst hi hj; dsimp [B, Ψ]
    rw [Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul, neg_neg,
      deformedNSBracket_nsG_nsG, deformedNSBracket_nsG_nsG, add_comm l k]
    congr 1
    by_cases hkl : l + k + 1 = 0
    · have hkl' : k + l + 1 = 0 := by omega
      simp only [hkl', ↓reduceIte]
      rw [nsGModeCocycle_symm hkl']
    · have hkl' : ¬(k + l + 1 = 0) := by omega
      simp [hkl']

/-- **Exact `(L_m, G_{k+1/2}, G_{l+1/2})` graded Jacobiator formula**:
for all `m, k, l : ℤ`, the graded Jacobiator of `deformedNSBracket K αL κL κC` on
`(nsL K m, nsG K k, nsG K l)` vanishes when `m + k + l + 1 ≠ 0` and equals
`(algebraMap ℚ K (((m : ℚ) ^ 3 - m) / 2) * (2 * αL * κL - κC)) • nsC K` when
`m + k + l + 1 = 0`. -/
theorem deformedNSBracket_jacobi_nsL_nsG_nsG (αL κL κC : K) (m k l : ℤ) :
    let B := deformedNSBracket K αL κL κC
    B (nsL K m) (B (nsG K k) (nsG K l)) -
      (B (B (nsL K m) (nsG K k)) (nsG K l) + B (nsG K k) (B (nsL K m) (nsG K l))) =
      if m + k + l + 1 = 0 then
        (algebraMap ℚ K (((m : ℚ) ^ 3 - m) / 2) * (2 * αL * κL - κC)) • nsC K
      else 0 := by
  intro B
  have hcR : ∀ (p : Prop) [Decidable p] (r : K) (u : NeveuSchwarz K),
      B u (if p then r • nsC K else 0) = 0 := fun _ _ _ _ ↦ by
    split_ifs <;> simp [B]
  dsimp [B]
  rw [deformedNSBracket_nsG_nsG, map_add, hcR, add_zero, map_smul,
    deformedNSBracket_nsL_nsL, deformedNSBracket_nsL_nsG, deformedNSBracket_nsL_nsG,
    LinearMap.map_smul₂, map_smul, deformedNSBracket_nsG_nsG,
    deformedNSBracket_nsG_nsG]
  have hz_rat : ∀ (a : ℤ) (v : NeveuSchwarz K), a • v = algebraMap ℚ K (a : ℚ) • v := fun a v ↦ by
    rw [map_intCast (algebraMap ℚ K) a, Int.cast_smul_eq_zsmul]
  rw [smul_add, smul_add, smul_add, hz_rat (m - (k + l + 1)), smul_smul, smul_smul, smul_smul,
    show m + (k + l + 1) = m + k + l + 1 by omega,
    show k + (m + l) + 1 = m + k + l + 1 by omega]
  have hmode_cancel : κL * algebraMap ℚ K (↑(m - (k + l + 1)) : ℚ) -
      (algebraMap ℚ K (nsLGWeight m k) * κL + algebraMap ℚ K (nsLGWeight m l) * κL) = 0 := by
    have hq : ((m - (k + l + 1) : ℤ) : ℚ) - (nsLGWeight m k + nsLGWeight m l) = 0 := by
      rw [nsLGWeight_apply, nsLGWeight_apply, halfIntVal_apply, halfIntVal_apply]
      push_cast; ring
    calc κL * algebraMap ℚ K (↑(m - (k + l + 1)) : ℚ) -
          (algebraMap ℚ K (nsLGWeight m k) * κL + algebraMap ℚ K (nsLGWeight m l) * κL)
        = algebraMap ℚ K (((m - (k + l + 1) : ℤ) : ℚ) -
            (nsLGWeight m k + nsLGWeight m l)) * κL := by
            simp only [map_sub, map_add]; ring
      _ = 0 := by rw [hq, map_zero, zero_mul]
  by_cases hsum : m + k + l + 1 = 0
  · simp only [hsum, ↓reduceIte, smul_smul]
    have hsplit_ac (a₁ a₂ b₁ b₂ c₁ c₂ : NeveuSchwarz K) :
        (a₁ + a₂) - ((b₁ + b₂) + (c₁ + c₂)) = (a₁ - (b₁ + c₁)) + (a₂ - (b₂ + c₂)) := by abel
    rw [hsplit_ac, ← add_smul, ← sub_smul, hmode_cancel, zero_smul, zero_add,
      ← add_smul, ← sub_smul]
    congr 1
    have hpoly : nsLGWeight m k * nsGModeCocycle (m + k) +
        nsLGWeight m l * nsGModeCocycle k = ((m : ℚ) ^ 3 - m) / 2 := by
      have hl : (l : ℚ) = -(m : ℚ) - (k : ℚ) - 1 := by
        exact_mod_cast (show l = -m - k - 1 by omega)
      rw [nsLGWeight_apply, nsLGWeight_apply, halfIntVal_apply, halfIntVal_apply,
        nsGModeCocycle_eq_mul, nsGModeCocycle_eq_mul]
      push_cast; rw [hl]; ring
    calc κL * (algebraMap ℚ K ((m : ℚ) ^ 3 - m) * αL) -
          (algebraMap ℚ K (nsLGWeight m k) * (algebraMap ℚ K (nsGModeCocycle (m + k)) * κC) +
            algebraMap ℚ K (nsLGWeight m l) * (algebraMap ℚ K (nsGModeCocycle k) * κC))
        = algebraMap ℚ K ((m : ℚ) ^ 3 - m) * (αL * κL) -
            algebraMap ℚ K (nsLGWeight m k * nsGModeCocycle (m + k) +
              nsLGWeight m l * nsGModeCocycle k) * κC := by
          rw [map_add, map_mul, map_mul]; ring
      _ = algebraMap ℚ K (((m : ℚ) ^ 3 - m) / 2) * (2 * αL * κL - κC) := by
          have hm2 : ((m : ℚ) ^ 3 - m) = 2 * (((m : ℚ) ^ 3 - m) / 2) := by ring
          rw [hpoly]; conv_lhs => lhs; lhs; rw [hm2]
          rw [map_mul, map_ofNat]; ring
  · simp only [hsum, ↓reduceIte, smul_zero, add_zero]
    rw [← add_smul, ← sub_smul, hmode_cancel, zero_smul]

private lemma deformedNSBracket_jacobi_nsL_nsL_nsL (αL κL κC : K) (m n p : ℤ) :
    let B := deformedNSBracket K αL κL κC
    B (nsL K m) (B (nsL K n) (nsL K p)) =
      B (B (nsL K m) (nsL K n)) (nsL K p) + B (nsL K n) (B (nsL K m) (nsL K p)) := by
  intro B
  have hzL : ∀ (a : ℤ) (u v : NeveuSchwarz K), B (a • u) v = a • B u v := fun a u v ↦ by
    rw [← Int.cast_smul_eq_zsmul K, map_smul, LinearMap.smul_apply, Int.cast_smul_eq_zsmul]
  have hzR : ∀ (a : ℤ) (u v : NeveuSchwarz K), B u (a • v) = a • B u v := fun a u v ↦ by
    rw [← Int.cast_smul_eq_zsmul K, map_smul, Int.cast_smul_eq_zsmul]
  have hcR : ∀ (q : Prop) [Decidable q] (r : K) (u : NeveuSchwarz K),
      B u (if q then r • nsC K else 0) = 0 := fun _ _ _ _ ↦ by split_ifs <;> simp [B]
  have hcL : ∀ (q : Prop) [Decidable q] (r : K) (u : NeveuSchwarz K),
      B (if q then r • nsC K else 0) u = 0 := fun _ _ _ _ ↦ by split_ifs <;> simp [B]
  dsimp [B]
  rw [deformedNSBracket_nsL_nsL K αL κL κC n p, map_add, hcR, add_zero, hzR,
    deformedNSBracket_nsL_nsL K αL κL κC m (n + p),
    deformedNSBracket_nsL_nsL K αL κL κC m n, LinearMap.map_add₂, hcL, add_zero, hzL,
    deformedNSBracket_nsL_nsL K αL κL κC (m + n) p,
    deformedNSBracket_nsL_nsL K αL κL κC m p, map_add, hcR, add_zero, hzR,
    deformedNSBracket_nsL_nsL K αL κL κC n (m + p),
    smul_add, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    show m + (n + p) = m + n + p by omega, show n + (m + p) = m + n + p by omega,
    add_add_add_comm, ← add_smul]
  congr 1
  · congr 1; ring
  · by_cases hsum : m + n + p = 0
    · simp only [hsum, ↓reduceIte]
      have hz_mul : ∀ (a : ℤ) (r : K), a • (r • nsC K) = (algebraMap ℚ K (a : ℚ) * r) • nsC K :=
        fun a r ↦ by rw [map_intCast (algebraMap ℚ K) a, ← Int.cast_smul_eq_zsmul K a, smul_smul]
      rw [hz_mul (n - p), hz_mul (m - n), hz_mul (m - p), ← add_smul]
      congr 1
      have hp : (p : ℚ) = -(m : ℚ) - (n : ℚ) := by exact_mod_cast (show p = -m - n by omega)
      have hjac_q : ((n - p : ℤ) : ℚ) * ((m : ℚ) ^ 3 - m) -
          (((m - n : ℤ) : ℚ) * (((m + n : ℤ) : ℚ) ^ 3 - ((m + n : ℤ) : ℚ)) +
            ((m - p : ℤ) : ℚ) * ((n : ℚ) ^ 3 - n)) = 0 := by
        push_cast; rw [hp]; ring
      calc algebraMap ℚ K (↑(n - p) : ℚ) * (algebraMap ℚ K ((m : ℚ) ^ 3 - m) * αL)
          = (algebraMap ℚ K (((n - p : ℤ) : ℚ) * ((m : ℚ) ^ 3 - m) -
              (((m - n : ℤ) : ℚ) * (((m + n : ℤ) : ℚ) ^ 3 - ((m + n : ℤ) : ℚ)) +
                ((m - p : ℤ) : ℚ) * ((n : ℚ) ^ 3 - n))) +
            (algebraMap ℚ K (((m - n : ℤ) : ℚ) * (((m + n : ℤ) : ℚ) ^ 3 - ((m + n : ℤ) : ℚ))) +
              algebraMap ℚ K (((m - p : ℤ) : ℚ) * ((n : ℚ) ^ 3 - n)))) * αL := by
              simp only [map_sub, map_add, map_mul]; ring
        _ = algebraMap ℚ K (↑(m - n) : ℚ) *
              (algebraMap ℚ K (((m + n : ℤ) : ℚ) ^ 3 - ↑(m + n)) * αL) +
            algebraMap ℚ K (↑(m - p) : ℚ) *
              (algebraMap ℚ K ((n : ℚ) ^ 3 - n) * αL) := by
              rw [hjac_q, map_zero, zero_add]; simp only [map_mul]; ring
    · simp only [hsum, ↓reduceIte, smul_zero, add_zero]

private lemma deformedNSBracket_jacobi_nsL_nsL_nsG (αL κL κC : K) (m n k : ℤ) :
    let B := deformedNSBracket K αL κL κC
    B (nsL K m) (B (nsL K n) (nsG K k)) =
      B (B (nsL K m) (nsL K n)) (nsG K k) + B (nsL K n) (B (nsL K m) (nsG K k)) := by
  intro B
  have hzL : ∀ (a : ℤ) (u v : NeveuSchwarz K), B (a • u) v = a • B u v := fun a u v ↦ by
    rw [← Int.cast_smul_eq_zsmul K, map_smul, LinearMap.smul_apply, Int.cast_smul_eq_zsmul]
  have hcL : ∀ (q : Prop) [Decidable q] (r : K) (u : NeveuSchwarz K),
      B (if q then r • nsC K else 0) u = 0 := fun _ _ _ _ ↦ by split_ifs <;> simp [B]
  dsimp [B]
  rw [deformedNSBracket_nsL_nsG, map_smul, deformedNSBracket_nsL_nsG,
    deformedNSBracket_nsL_nsL, LinearMap.map_add₂, hcL, add_zero, hzL,
    deformedNSBracket_nsL_nsG, deformedNSBracket_nsL_nsG, map_smul, deformedNSBracket_nsL_nsG]
  have hz_rat : ∀ (a : ℤ) (v : NeveuSchwarz K), a • v = algebraMap ℚ K (a : ℚ) • v := fun a v ↦ by
    rw [map_intCast (algebraMap ℚ K) a, Int.cast_smul_eq_zsmul]
  rw [hz_rat (m - n), smul_smul, smul_smul, smul_smul,
    show m + (n + k) = m + n + k by omega, show n + (m + k) = m + n + k by omega,
    ← add_smul, ← map_mul, ← map_mul, ← map_mul, ← map_add]
  congr 2
  rw [nsLGWeight_apply, nsLGWeight_apply, nsLGWeight_apply, nsLGWeight_apply, nsLGWeight_apply,
    halfIntVal_apply, halfIntVal_apply, halfIntVal_apply]
  push_cast; ring

private lemma deformedNSBracket_jacobi_nsG_nsG_nsG (αL κL κC : K) (k l p : ℤ) :
    let B := deformedNSBracket K αL κL κC
    B (nsG K k) (B (nsG K l) (nsG K p)) =
      B (B (nsG K k) (nsG K l)) (nsG K p) - B (nsG K l) (B (nsG K k) (nsG K p)) := by
  intro B
  have hcR : ∀ (q : Prop) [Decidable q] (r : K) (u : NeveuSchwarz K),
      B u (if q then r • nsC K else 0) = 0 := fun _ _ _ _ ↦ by split_ifs <;> simp [B]
  have hcL : ∀ (q : Prop) [Decidable q] (r : K) (u : NeveuSchwarz K),
      B (if q then r • nsC K else 0) u = 0 := fun _ _ _ _ ↦ by split_ifs <;> simp [B]
  dsimp [B]
  rw [deformedNSBracket_nsG_nsG K αL κL κC l p, map_add, hcR, add_zero, map_smul,
    deformedNSBracket_nsG_nsL,
    deformedNSBracket_nsG_nsG K αL κL κC k l, LinearMap.map_add₂, hcL, add_zero,
    LinearMap.map_smul₂, deformedNSBracket_nsL_nsG,
    deformedNSBracket_nsG_nsG K αL κL κC k p, map_add, hcR, add_zero, map_smul,
    deformedNSBracket_nsG_nsL]
  rw [smul_neg, smul_neg, sub_neg_eq_add, smul_smul, smul_smul, smul_smul, ← neg_smul,
    show (l + p + 1) + k = k + l + p + 1 by omega,
    show (k + l + 1) + p = k + l + p + 1 by omega,
    show (k + p + 1) + l = k + l + p + 1 by omega, ← add_smul]
  congr 1
  have hq : -nsLGWeight (l + p + 1) k =
      nsLGWeight (k + l + 1) p + nsLGWeight (k + p + 1) l := by
    rw [nsLGWeight_apply, nsLGWeight_apply, nsLGWeight_apply,
      halfIntVal_apply, halfIntVal_apply, halfIntVal_apply]
    push_cast; ring
  calc -(κL * algebraMap ℚ K (nsLGWeight (l + p + 1) k))
      = κL * algebraMap ℚ K (-nsLGWeight (l + p + 1) k) := by rw [map_neg]; ring
    _ = κL * algebraMap ℚ K (nsLGWeight (k + l + 1) p) +
          κL * algebraMap ℚ K (nsLGWeight (k + p + 1) l) := by rw [hq, map_add]; ring

private noncomputable def nsJacobiBilin (αL κL κC : K) (u : ℤˣ) (z : NeveuSchwarz K) :
    NeveuSchwarz K →ₗ[K] NeveuSchwarz K →ₗ[K] NeveuSchwarz K :=
  let B := deformedNSBracket K αL κL κC
  LinearMap.mk₂ K
    (fun x y ↦ B x (B y z) - (B (B x y) z + u • B y (B x z)))
    (fun x₁ x₂ y ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add]; abel)
    (fun r x y ↦ by
      have hu : ∀ a : NeveuSchwarz K, u • (r • a) = r • (u • a) := fun a ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl <;> simp
      simp only [map_smul, LinearMap.smul_apply, hu, smul_add, smul_sub])
    (fun x y₁ y₂ ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add]; abel)
    (fun r x y ↦ by
      have hu : ∀ a : NeveuSchwarz K, u • (r • a) = r • (u • a) := fun a ↦ by
        rcases Int.units_eq_one_or u with rfl | rfl <;> simp
      simp only [map_smul, LinearMap.smul_apply, hu, smul_add, smul_sub])

private noncomputable def nsJacobiTrilin (αL κL κC : K) (u : ℤˣ) (x y : NeveuSchwarz K) :
    NeveuSchwarz K →ₗ[K] NeveuSchwarz K where
  toFun z := nsJacobiBilin K αL κL κC u z x y
  map_add' z₁ z₂ := by
    dsimp [nsJacobiBilin]
    simp only [map_add, smul_add]; abel
  map_smul' r z := by
    dsimp [nsJacobiBilin]
    have hu : ∀ a : NeveuSchwarz K, u • (r • a) = r • (u • a) := fun a ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl <;> simp
    simp only [map_smul, hu, smul_add, smul_sub]

/-- **Sharp graded Jacobi criterion for the three-parameter Neveu–Schwarz bracket**:
`deformedNSBracket K αL κL κC` satisfies the graded Jacobi identity on homogeneous elements of
`(NeveuSchwarz K, neveuSchwarzGrading K)` **if and only if** `κC = 2 * αL * κL`. -/
theorem deformedNSBracket_jacobi_iff (αL κL κC : K) :
    (∀ ⦃i j : ZMod 2⦄ ⦃x y : NeveuSchwarz K⦄ (z : NeveuSchwarz K),
      x ∈ neveuSchwarzGrading K i → y ∈ neveuSchwarzGrading K j →
        deformedNSBracket K αL κL κC x (deformedNSBracket K αL κL κC y z) =
          deformedNSBracket K αL κL κC (deformedNSBracket K αL κL κC x y) z +
            Superalgebra.koszulSign i j •
              deformedNSBracket K αL κL κC y (deformedNSBracket K αL κL κC x z)) ↔
      κC = 2 * αL * κL := by
  let B := deformedNSBracket K αL κL κC
  constructor
  · intro hjac
    have hinst := hjac (nsG K (-1)) (nsL_mem_grading_zero K 2) (nsG_mem_grading_one K (-2))
    rw [Superalgebra.koszulSign_zero_left, one_smul] at hinst
    have hdiff : B (nsL K 2) (B (nsG K (-2)) (nsG K (-1))) -
        (B (B (nsL K 2) (nsG K (-2))) (nsG K (-1)) +
          B (nsG K (-2)) (B (nsL K 2) (nsG K (-1)))) = 0 := sub_eq_zero.mpr hinst
    rw [deformedNSBracket_jacobi_nsL_nsG_nsG] at hdiff
    simp only [show (2 : ℤ) + -2 + -1 + 1 = 0 by omega, ↓reduceIte] at hdiff
    have hcent := congrArg NeveuSchwarz.central hdiff
    simp only [ns_smul_central, nsC_central, smul_eq_mul, mul_one, ns_zero_central] at hcent
    have h3 : (((2 : ℤ) : ℚ) ^ 3 - (2 : ℤ)) / 2 = 3 := by norm_num
    rw [h3] at hcent
    have hcancel : algebraMap ℚ K (1 / 3) * (algebraMap ℚ K 3 * (2 * αL * κL - κC)) = 0 := by
      rw [hcent, mul_zero]
    rw [← mul_assoc, ← map_mul, show (1 / 3 : ℚ) * 3 = 1 by norm_num, map_one, one_mul] at hcancel
    exact (sub_eq_zero.mp hcancel).symm
  · intro hrel i j x y z hx hy
    have hLGG : ∀ (m k l : ℤ),
        B (nsL K m) (B (nsG K k) (nsG K l)) =
          B (B (nsL K m) (nsG K k)) (nsG K l) + B (nsG K k) (B (nsL K m) (nsG K l)) := by
      intro m k l
      have hsub := deformedNSBracket_jacobi_nsL_nsG_nsG K αL κL κC m k l
      dsimp only at hsub
      have hzero : 2 * αL * κL - κC = 0 := sub_eq_zero.mpr hrel.symm
      rw [hzero, mul_zero, zero_smul, ite_self] at hsub
      exact sub_eq_zero.mp hsub
    have hLG_L : ∀ (m k n : ℤ),
        B (nsL K m) (B (nsG K k) (nsL K n)) =
          B (B (nsL K m) (nsG K k)) (nsL K n) + B (nsG K k) (B (nsL K m) (nsL K n)) := by
      intro m k n
      have h1 := deformedNSBracket_jacobi_nsL_nsL_nsG K αL κL κC m n k
      dsimp only at h1
      have hsk_nk : B (nsG K k) (nsL K n) = -B (nsL K n) (nsG K k) := by
        have hs := deformedNSBracket_skew K αL κL κC
          (nsG_mem_grading_one K k) (nsL_mem_grading_zero K n)
        rw [Superalgebra.koszulSign_zero_right, one_smul] at hs
        exact hs
      have hsk_mk_n : B (B (nsL K m) (nsG K k)) (nsL K n) =
          -B (nsL K n) (B (nsL K m) (nsG K k)) := by
        have hs := deformedNSBracket_skew K αL κL κC
          (deformedNSBracket_mem_grading K αL κL κC
            (nsL_mem_grading_zero K m) (nsG_mem_grading_one K k))
          (nsL_mem_grading_zero K n)
        rw [Superalgebra.koszulSign_zero_right, one_smul] at hs
        exact hs
      have hsk_k_mn : B (nsG K k) (B (nsL K m) (nsL K n)) =
          -B (B (nsL K m) (nsL K n)) (nsG K k) := by
        have hs := deformedNSBracket_skew K αL κL κC
          (nsG_mem_grading_one K k)
          (deformedNSBracket_mem_grading K αL κL κC
            (nsL_mem_grading_zero K m) (nsL_mem_grading_zero K n))
        rw [zero_add, Superalgebra.koszulSign_zero_right, one_smul] at hs
        exact hs
      rw [hsk_nk, map_neg, hsk_mk_n, hsk_k_mn, h1]; abel
    have hGL_L : ∀ (k m n : ℤ),
        B (nsG K k) (B (nsL K m) (nsL K n)) =
          B (B (nsG K k) (nsL K m)) (nsL K n) + B (nsL K m) (B (nsG K k) (nsL K n)) := by
      intro k m n
      have hsk : B (nsG K k) (nsL K m) = -B (nsL K m) (nsG K k) := by
        have hs := deformedNSBracket_skew K αL κL κC
          (nsG_mem_grading_one K k) (nsL_mem_grading_zero K m)
        rw [Superalgebra.koszulSign_zero_right, one_smul] at hs
        exact hs
      rw [hsk, LinearMap.map_neg₂, hLG_L m k n]; abel
    have hGL_G : ∀ (k m l : ℤ),
        B (nsG K k) (B (nsL K m) (nsG K l)) =
          B (B (nsG K k) (nsL K m)) (nsG K l) + B (nsL K m) (B (nsG K k) (nsG K l)) := by
      intro k m l
      have hsk : B (nsG K k) (nsL K m) = -B (nsL K m) (nsG K k) := by
        have hs := deformedNSBracket_skew K αL κL κC
          (nsG_mem_grading_one K k) (nsL_mem_grading_zero K m)
        rw [Superalgebra.koszulSign_zero_right, one_smul] at hs
        exact hs
      rw [hsk, LinearMap.map_neg₂, hLGG m k l]; abel
    have hGG_L : ∀ (k l m : ℤ),
        B (nsG K k) (B (nsG K l) (nsL K m)) =
          B (B (nsG K k) (nsG K l)) (nsL K m) - B (nsG K l) (B (nsG K k) (nsL K m)) := by
      intro k l m
      have h1 := hLGG m k l
      have hsk_lm : B (nsG K l) (nsL K m) = -B (nsL K m) (nsG K l) := by
        have hs := deformedNSBracket_skew K αL κL κC
          (nsG_mem_grading_one K l) (nsL_mem_grading_zero K m)
        rw [Superalgebra.koszulSign_zero_right, one_smul] at hs
        exact hs
      have hsk_km : B (nsG K k) (nsL K m) = -B (nsL K m) (nsG K k) := by
        have hs := deformedNSBracket_skew K αL κL κC
          (nsG_mem_grading_one K k) (nsL_mem_grading_zero K m)
        rw [Superalgebra.koszulSign_zero_right, one_smul] at hs
        exact hs
      have hsk_kl_m : B (B (nsG K k) (nsG K l)) (nsL K m) =
          -B (nsL K m) (B (nsG K k) (nsG K l)) := by
        have hs := deformedNSBracket_skew K αL κL κC
          (deformedNSBracket_mem_grading K αL κL κC
            (nsG_mem_grading_one K k) (nsG_mem_grading_one K l))
          (nsL_mem_grading_zero K m)
        rw [Superalgebra.koszulSign_zero_right, one_smul] at hs
        exact hs
      have hsk_l_mk : B (nsG K l) (B (nsL K m) (nsG K k)) =
          B (B (nsL K m) (nsG K k)) (nsG K l) := by
        have hs := deformedNSBracket_skew K αL κL κC
          (nsG_mem_grading_one K l)
          (deformedNSBracket_mem_grading K αL κL κC
            (nsL_mem_grading_zero K m) (nsG_mem_grading_one K k))
        rw [zero_add, Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul, neg_neg] at hs
        exact hs
      rw [hsk_lm, map_neg, hsk_km, map_neg, hsk_kl_m, hsk_l_mk, h1]; abel
    suffices hzero : nsJacobiTrilin K αL κL κC (Superalgebra.koszulSign i j) x y = 0 from
      sub_eq_zero.mp (LinearMap.congr_fun hzero z)
    refine linearMap_ext_ns (fun p ↦ ?_) (fun p ↦ ?_) ?_
    · change nsJacobiBilin K αL κL κC (Superalgebra.koszulSign i j) (nsL K p) x y = 0
      exact nsBilin_eq_of_basis K
        (nsJacobiBilin K αL κL κC (Superalgebra.koszulSign i j) (nsL K p)) 0
        (fun _ ↦ by simp [nsJacobiBilin]) (fun _ ↦ by simp [nsJacobiBilin]) hx hy
        (fun hi hj m n ↦ by
          subst hi hj; dsimp [nsJacobiBilin]; rw [Superalgebra.koszulSign_zero_left, one_smul]
          exact sub_eq_zero.mpr (deformedNSBracket_jacobi_nsL_nsL_nsL K αL κL κC m n p))
        (fun hi hj m k ↦ by
          subst hi hj; dsimp [nsJacobiBilin]; rw [Superalgebra.koszulSign_zero_left, one_smul]
          exact sub_eq_zero.mpr (hLG_L m k p))
        (fun hi hj k m ↦ by
          subst hi hj; dsimp [nsJacobiBilin]; rw [Superalgebra.koszulSign_zero_right, one_smul]
          exact sub_eq_zero.mpr (hGL_L k m p))
        (fun hi hj k l ↦ by
          subst hi hj; dsimp [nsJacobiBilin]
          rw [Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul, ← sub_eq_add_neg]
          exact sub_eq_zero.mpr (hGG_L k l p))
    · change nsJacobiBilin K αL κL κC (Superalgebra.koszulSign i j) (nsG K p) x y = 0
      exact nsBilin_eq_of_basis K
        (nsJacobiBilin K αL κL κC (Superalgebra.koszulSign i j) (nsG K p)) 0
        (fun _ ↦ by simp [nsJacobiBilin]) (fun _ ↦ by simp [nsJacobiBilin]) hx hy
        (fun hi hj m n ↦ by
          subst hi hj; dsimp [nsJacobiBilin]; rw [Superalgebra.koszulSign_zero_left, one_smul]
          exact sub_eq_zero.mpr (deformedNSBracket_jacobi_nsL_nsL_nsG K αL κL κC m n p))
        (fun hi hj m k ↦ by
          subst hi hj; dsimp [nsJacobiBilin]; rw [Superalgebra.koszulSign_zero_left, one_smul]
          exact sub_eq_zero.mpr (hLGG m k p))
        (fun hi hj k m ↦ by
          subst hi hj; dsimp [nsJacobiBilin]; rw [Superalgebra.koszulSign_zero_right, one_smul]
          exact sub_eq_zero.mpr (hGL_G k m p))
        (fun hi hj k l ↦ by
          subst hi hj; dsimp [nsJacobiBilin]
          rw [Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul, ← sub_eq_add_neg]
          exact sub_eq_zero.mpr (deformedNSBracket_jacobi_nsG_nsG_nsG K αL κL κC k l p))
    · change nsJacobiBilin K αL κL κC (Superalgebra.koszulSign i j) (nsC K) x y = 0
      simp [nsJacobiBilin]

/-- Any parameter triple `(αL, κL, κC)` satisfying `κC = 2 * αL * κL` endows
`(NeveuSchwarz K, neveuSchwarzGrading K)` with a `LieSuperalgebra` structure. -/
@[instance_reducible] noncomputable def lieSuperalgebraOfJacobi {αL κL κC : K}
    (h : κC = 2 * αL * κL) : LieSuperalgebra K (neveuSchwarzGrading K) where
  bracket := deformedNSBracket K αL κL κC
  bracket_mem_grading {_ _ _ _} hx hy := deformedNSBracket_mem_grading K αL κL κC hx hy
  bracket_skew {_ _ _ _} hx hy := deformedNSBracket_skew K αL κL κC hx hy
  bracket_jacobi := (deformedNSBracket_jacobi_iff K αL κL κC).mpr h

/-- Canonical Friedan–Martinec–Shenker `LieSuperalgebra` instance on `NeveuSchwarz K`
(`αL = 1 / 12`, `κL = 2`, `κC = 1 / 3`). -/
noncomputable instance instLieSuperalgebraNeveuSchwarz :
    LieSuperalgebra K (neveuSchwarzGrading K) :=
  lieSuperalgebraOfJacobi K
    (αL := algebraMap ℚ K (1 / 12)) (κL := 2) (κC := algebraMap ℚ K (1 / 3))
    (by
      have hq : (1 / 3 : ℚ) = 2 * (1 / 12) * 2 := by norm_num
      rw [hq, map_mul, map_mul, map_ofNat])

omit [Algebra ℚ K] in
/-- The 5-dimensional `osp(1|2)` submodule spanned by `{L_{-1}, L_0, L_1, G_{-1/2}, G_{1/2}}`. -/
def osp12Submodule : Submodule K (NeveuSchwarz K) where
  carrier := {x | (∀ m : ℤ, m < -1 ∨ 1 < m → x.evenMode m = 0) ∧
    (∀ k : ℤ, k < -1 ∨ 0 < k → x.oddMode k = 0) ∧ x.central = 0}
  zero_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, rfl⟩
  add_mem' {a b} ha hb :=
    ⟨fun m hm ↦ by change a.evenMode m + b.evenMode m = 0; simp [ha.1 m hm, hb.1 m hm],
     fun k hk ↦ by change a.oddMode k + b.oddMode k = 0; simp [ha.2.1 k hk, hb.2.1 k hk],
     by change a.central + b.central = 0; simp [ha.2.2, hb.2.2]⟩
  smul_mem' r {x} hx :=
    ⟨fun m hm ↦ by change r • x.evenMode m = 0; simp [hx.1 m hm],
     fun k hk ↦ by change r • x.oddMode k = 0; simp [hx.2.1 k hk],
     by change r • x.central = 0; simp [hx.2.2]⟩

omit [Algebra ℚ K] in
@[simp, grind =] theorem mem_osp12Submodule_iff {x : NeveuSchwarz K} :
    x ∈ osp12Submodule K ↔
      (∀ m : ℤ, m < -1 ∨ 1 < m → x.evenMode m = 0) ∧
      (∀ k : ℤ, k < -1 ∨ 0 < k → x.oddMode k = 0) ∧ x.central = 0 := Iff.rfl

/-- `osp12Submodule K` is closed under `deformedNSBracket K αL κL κC` with zero central anomaly for
ALL parameters `αL, κL, κC : K`. -/
theorem deformedNSBracket_mem_osp12Submodule (αL κL κC : K) {x y : NeveuSchwarz K}
    (hx : x ∈ osp12Submodule K) (hy : y ∈ osp12Submodule K) :
    deformedNSBracket K αL κL κC x y ∈ osp12Submodule K := by
  rw [mem_osp12Submodule_iff] at hx hy ⊢
  rw [deformedNSBracket_def]; dsimp only
  have he_supp : ∀ {w : NeveuSchwarz K},
      (∀ m : ℤ, m < -1 ∨ 1 < m → w.evenMode m = 0) →
      ∀ m ∈ w.evenMode.support, -1 ≤ m ∧ m ≤ 1 := fun h m hm ↦
    ⟨by_contra fun hc ↦ (Finsupp.mem_support_iff.mp hm) (h m (Or.inl (by omega))),
     by_contra fun hc ↦ (Finsupp.mem_support_iff.mp hm) (h m (Or.inr (by omega)))⟩
  have ho_supp : ∀ {w : NeveuSchwarz K},
      (∀ k : ℤ, k < -1 ∨ 0 < k → w.oddMode k = 0) →
      ∀ k ∈ w.oddMode.support, -1 ≤ k ∧ k ≤ 0 := fun h k hk ↦
    ⟨by_contra fun hc ↦ (Finsupp.mem_support_iff.mp hk) (h k (Or.inl (by omega))),
     by_contra fun hc ↦ (Finsupp.mem_support_iff.mp hk) (h k (Or.inr (by omega)))⟩
  refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_, ?_⟩
  · rw [Finsupp.add_apply, Finsupp.sum_apply, Finsupp.sum, Finsupp.sum_apply, Finsupp.sum]
    have h1 : (∑ m ∈ x.evenMode.support,
        (y.evenMode.sum fun n b ↦
          ((m - n : ℤ) • (x.evenMode m * b)) • Finsupp.single (m + n) (1 : K)) p) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finsupp.sum_apply, Finsupp.sum]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hm' := he_supp hx.1 m hm; have hn' := he_supp hy.1 n hn
      by_cases hmn : m + n = p
      · have h_eq : m = n := by omega
        subst h_eq; simp
      · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hmn), smul_zero]
    have h2 : (∑ k ∈ x.oddMode.support,
        (y.oddMode.sum fun l b ↦
          (κL * (x.oddMode k * b)) • Finsupp.single (k + l + 1) (1 : K)) p) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finsupp.sum_apply, Finsupp.sum]
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      have hk' := ho_supp hx.2.1 k hk; have hl' := ho_supp hy.2.1 l hl
      have hne : p ≠ k + l + 1 := by omega
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne, smul_zero]
    rw [h1, h2, add_zero]
  · rw [Finsupp.sub_apply, Finsupp.sum_apply, Finsupp.sum, Finsupp.sum_apply, Finsupp.sum]
    have h1 : (∑ m ∈ x.evenMode.support,
        (y.oddMode.sum fun k b ↦
          (algebraMap ℚ K (nsLGWeight m k) * (x.evenMode m * b)) •
            Finsupp.single (m + k) (1 : K)) q) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finsupp.sum_apply, Finsupp.sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hm' := he_supp hx.1 m hm; have hk' := ho_supp hy.2.1 k hk
      by_cases hmk : m + k = q
      · have hw0 : nsLGWeight m k = 0 := by
          have hcases : (m = -1 ∧ k = -1) ∨ (m = 1 ∧ k = 0) := by omega
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            (rw [nsLGWeight_apply, halfIntVal_apply]; norm_num)
        rw [hw0, map_zero, zero_mul, zero_smul, Finsupp.zero_apply]
      · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hmk), smul_zero]
    have h2 : (∑ k ∈ x.oddMode.support,
        (y.evenMode.sum fun m b ↦
          (algebraMap ℚ K (nsLGWeight m k) * (x.oddMode k * b)) •
            Finsupp.single (m + k) (1 : K)) q) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Finsupp.sum_apply, Finsupp.sum]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hk' := ho_supp hx.2.1 k hk; have hm' := he_supp hy.1 m hm
      by_cases hmk : m + k = q
      · have hw0 : nsLGWeight m k = 0 := by
          have hcases : (m = -1 ∧ k = -1) ∨ (m = 1 ∧ k = 0) := by omega
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            (rw [nsLGWeight_apply, halfIntVal_apply]; norm_num)
        rw [hw0, map_zero, zero_mul, zero_smul, Finsupp.zero_apply]
      · rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hmk), smul_zero]
    rw [h1, h2, sub_self]
  · rw [Finsupp.sum, Finsupp.sum]
    have h1 : ∑ m ∈ x.evenMode.support,
        (x.evenMode m * y.evenMode (-m)) * (algebraMap ℚ K ((m : ℚ) ^ 3 - m) * αL) = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm' := he_supp hx.1 m hm
      have hcases : m = -1 ∨ m = 0 ∨ m = 1 := by omega
      rcases hcases with rfl | rfl | rfl <;> norm_num
    have h2 : ∑ k ∈ x.oddMode.support,
        (x.oddMode k * y.oddMode (-k - 1)) * (algebraMap ℚ K (nsGModeCocycle k) * κC) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk' := ho_supp hx.2.1 k hk
      have hcases : k = -1 ∨ k = 0 := by omega
      rcases hcases with rfl | rfl
      · rw [nsGModeCocycle_neg_one]; simp
      · rw [nsGModeCocycle_zero]; simp
    rw [h1, h2, add_zero]

end DeformedBracket

end LieAlgebra.Virasoro
