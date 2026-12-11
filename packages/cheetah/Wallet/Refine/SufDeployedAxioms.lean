import Wallet.Instance.SufDeployed
import Wallet.Instance.SufDeployedV2

/-! # `#print axioms` for this module group: every row must be std3 (`propext`,
`Classical.choice`, `Quot.sound`) or a subset. -/

-- deployed (c, s) form → model (R, z) form, SUF (random-oracle run invariant)
#print axioms Wallet.Refine.SufDeployed.run_deployed_eq
#print axioms Wallet.Refine.SufDeployed.run_model_eq
#print axioms Wallet.Refine.SufDeployed.joint_inv
#print axioms Wallet.Refine.SufDeployed.sufAdvantage_le
-- nonzero keys, signer identification, deployed form (uniform nonce)
#print axioms Wallet.Refine.SufDeployed.sufAdvantage_withNonzeroKey_le
#print axioms Wallet.Refine.SufDeployed.sufAdvantage_direct_eq
#print axioms Wallet.Refine.SufDeployed.deployed_suf_cma_full
#print axioms Wallet.Refine.SufDeployed.deployed_suf_cma_full_trunc
-- key prefixing, limb encoding, SUF-CMA
#print axioms Wallet.Refine.SufDeployed.strongUnforgeableExperiment_prefixAdv
#print axioms Wallet.Refine.SufDeployed.sufAdvantage_limb_le
#print axioms Wallet.Refine.SufDeployed.deployed_suf_cma_keyprefixed
#print axioms Wallet.Refine.SufDeployed.deployed_suf_cma_keyprefixed_trunc
-- deterministic nonce (v1 closed, v1 Rényi, v2)
#print axioms Wallet.Refine.SufDeployed.deployed_det_suf_cma_closed
#print axioms Wallet.Refine.SufDeployed.deployed_det_suf_cma_renyi
#print axioms Wallet.Refine.SufDeployed.det_suf_cma_v2
-- real curve
#print axioms Wallet.Instance.cheetah_suf_cma
#print axioms Wallet.Instance.cheetah_det_suf_cma_closed
#print axioms Wallet.Instance.cheetah_det_suf_cma_closed_renyi
#print axioms Wallet.Instance.cheetah_det_suf_cma_closed_renyi_deployed
#print axioms Wallet.Instance.cheetah_det_suf_cma_closed_renyi_inhabited
#print axioms Wallet.Instance.cheetah_det_suf_cma_v2
#print axioms Wallet.Instance.cheetah_det_suf_cma_v2_inhabited
