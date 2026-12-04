module

public import PaperLib.Dynamics.MoralesRamisIntegrability.DarbouxMonodromy
public import PaperLib.Dynamics.MoralesRamisIntegrability.HypergeometricMonodromy
public import PaperLib.Dynamics.MoralesRamisIntegrability.KimuraTable

/-!
# Assembly of the Morales–Ramis–Simó Homogeneous Potential Integrability Theorem

This module combines the Darboux-curve monodromy virtual-abelianity theorem
(`Dynamics.virtuallyAbelian_yoshidaMonodromy_of_isMeromorphicallyIntegrable`), the hypergeometric
Kimura reduction (`Dynamics.inMoralesRamisTable_of_yoshidaMonodromy_virtuallyAbelian`), and the
unconditional dihedral regimes $k = \pm 2$ (`Dynamics.inMoralesRamisTable_two`,
`Dynamics.inMoralesRamisTable_neg_two`) into a complete proof under standard Lean axioms of the
Morales–Ramis–Simó homogeneous potential integrability theorem.

## Main declarations

- `Dynamics.inMoralesRamisTable_of_isMeromorphicallyIntegrable_proof`: complete proof in Lean with
  standard axioms of
  the Morales–Ramis–Simó homogeneous potential integrability theorem for all $n \ge 1$ and
  nonzero integer degrees $k \in \mathbb{Z} \setminus \{0\}$.
-/

@[expose] public section

namespace Dynamics

/-- Complete proof under standard Lean axioms of the Morales–Ramis–Simó homogeneous potential
integrability
theorem for all $n \ge 1$ and nonzero integer homogeneity degrees
$k \in \mathbb{Z} \setminus \{0\}$. -/
theorem inMoralesRamisTable_of_isMeromorphicallyIntegrable_proof
    {n : ℕ} [NeZero n] {k : ℤ} (hk : k ≠ 0)
    {U : (Fin n → ℂ) → ℂ} {Ω : Set (Fin n → ℂ)}
    (hcone : IsOpenScalingCone Ω) (hhom : IsComplexHomogeneousOn k U Ω)
    (hU : AnalyticOnNhd ℂ U Ω) (hint : IsMeromorphicallyIntegrable U Ω)
    {c : Fin n → ℂ} {lam : ℂ}
    (hdarb : IsDarbouxPoint U Ω c) (hyosh : IsYoshidaCoefficient U c lam) :
    InMoralesRamisTable k lam := by
  by_cases hk2 : k = 2
  · subst hk2
    exact inMoralesRamisTable_two lam
  · by_cases hkn2 : k = -2
    · subst hkn2
      exact inMoralesRamisTable_neg_two lam
    · exact inMoralesRamisTable_of_yoshidaMonodromy_virtuallyAbelian hk hk2 hkn2
        (virtuallyAbelian_yoshidaMonodromy_of_isMeromorphicallyIntegrable
          hk hcone hhom hU hint hdarb hyosh)

end Dynamics
