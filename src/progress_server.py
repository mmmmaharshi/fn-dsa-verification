#!/usr/bin/env python3
"""Live-reload server for the research progress dashboard.

Regenerates the dashboard from workspace files on each request. The page
polls /version and reloads itself when the snapshot changes.
"""

from __future__ import annotations

import hashlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from urllib.parse import urlparse

import progress_visualizer

HOST = "127.0.0.1"
PORT = 8765


def snapshot() -> tuple[str, str]:
    page = progress_visualizer.render()
    version = hashlib.sha256(page.encode("utf-8")).hexdigest()[:12]
    script = f"""<script>
(function() {{
  const version = "{version}";
  async function poll() {{
    try {{
      const r = await fetch("/version", {{cache: "no-store"}});
      if (r.ok && (await r.text()).trim() !== version) location.reload();
    }} catch (e) {{}}
  }}
  setInterval(poll, 2000);
}})();
</script>
"""
    page = page.replace("</body>", script + "</body>")
    progress_visualizer.OUT.write_text(page, encoding="utf-8")
    return page, version


class Handler(BaseHTTPRequestHandler):
    def do_GET(self) -> None:  # noqa: N802
        path = urlparse(self.path).path
        if path == "/version":
            page, version = snapshot()
            self.send_response(200)
            self.send_header("Content-Type", "text/plain")
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(version.encode("utf-8"))
            return
        if path in ("/", "/progress.html"):
            page, _ = snapshot()
            body = page.encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Cache-Control", "no-store")
            self.send_header("Content-Length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)
            return
        self.send_error(404)

    def log_message(self, fmt: str, *args: object) -> None:
        print(f"{self.address_string()} {fmt % args}", flush=True)


def main() -> None:
    server = ThreadingHTTPServer((HOST, PORT), Handler)
    print(f"serving progress visualizer at http://{HOST}:{PORT}", flush=True)
    server.serve_forever()


if __name__ == "__main__":
    main()
