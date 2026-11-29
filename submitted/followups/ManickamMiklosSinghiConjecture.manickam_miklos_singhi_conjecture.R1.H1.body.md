Step ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.R1.H1: the quadratic range n >= 8k^2 (Chowdhury-Sarkis-Shahriari 2014).
H1 is word for word the statement of variants.quadratic, so this file reuses the merged proof proofs/ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.variants.quadratic.lean unchanged (helpers in namespace OMA.MMSQuadratic).
Only the import line (OMAReductions.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1) and the OMA.solution target (OMA.R_..._R1.H1) differ; the k = 1 case uses variants.one.
Checked locally with oma_lean_check.sh against the built reduction module: 0 errors, 0 sorry; #print axioms gives propext, Classical.choice, Quot.sound only.
Not yet submitted: it can only be sent once reduction R1 is merged on the site.
