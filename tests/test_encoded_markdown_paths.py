"""Local Markdown URL paths must be decoded before checking the filesystem."""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from check_links import check_file


class EncodedMarkdownPathsTests(unittest.TestCase):
    def test_encoded_existing_paths_and_fragments(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ("my file.md", "中文.md", "part#one.md"):
                (root / name).write_text("", encoding="utf-8")
            readme = root / "README.md"
            readme.write_text("[space](my%20file.md)\n[unicode](%E4%B8%AD%E6%96%87.md)\n"
                              "[hash](part%23one.md#heading)\n", encoding="utf-8")
            self.assertEqual(check_file(readme, root), (3, []))

    def test_encoded_missing_path_is_still_broken(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            readme = root / "README.md"
            readme.write_text("[missing](no%20file.md)", encoding="utf-8")
            count, broken = check_file(readme, root)
            self.assertEqual(count, 1)
            self.assertEqual(broken, ["README.md:1: no%20file.md"])
